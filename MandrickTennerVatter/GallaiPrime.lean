import MandrickTennerVatter.PermBasics

/-!
# GallaiPrime: Chains, Modular Decomposition, and Gallai's Unique Transitive Orientation Theorem

Self-contained Lean 4 formalization (zero external dependencies) of:
1. Modular decomposition root theorem (maximal proper modules partition `Fin n` when `G` and `G.compl` are connected).
2. Brignall–Mandrick–Vatter's chains proof (arXiv:2609.08057) of Gallai's Theorem (1967):
   Every prime graph has a single edge forcing class, hence at most two transitive orientations
   (which are reversals of each other).
3. Unique realization of prime permutation graphs up to the 4 symmetries `{id, rev, σ, rev ∘ σ}`.
-/

namespace MTV

/-- Simple finite graph on `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ x, adj x x = false
  symm : ∀ x y, adj x y = adj y x

namespace Graph

def compl {n : Nat} (G : Graph n) : Graph n where
  adj x y := if x = y then false else !(G.adj x y)
  irrefl x := by simp
  symm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h', G.symm x y]

theorem adj_ne {n : Nat} (G : Graph n) {x y : Fin n} (h : G.adj x y = true) : x ≠ y := by
  intro heq; subst heq; rw [G.irrefl] at h; cases h

theorem compl_adj_iff {n : Nat} (G : Graph n) {x y : Fin n} (hne : x ≠ y) :
    G.compl.adj x y = true ↔ G.adj x y = false := by
  simp [compl, hne]

/-- A subset `M : Fin n → Prop` is a module of `G` if every vertex outside `M` agrees on `M`. -/
def IsModule {n : Nat} (G : Graph n) (M : Fin n → Prop) : Prop :=
  ∀ u v w, M u → M v → ¬ M w → G.adj w u = G.adj w v

def IsProperModule {n : Nat} (G : Graph n) (M : Fin n → Prop) : Prop :=
  IsModule G M ∧ (∃ u, M u) ∧ (∃ w, ¬ M w)

def IsNontrivialModule {n : Nat} (G : Graph n) (M : Fin n → Prop) : Prop :=
  IsModule G M ∧ (∃ u v, u ≠ v ∧ M u ∧ M v) ∧ (∃ w, ¬ M w)

def IsPrime {n : Nat} (G : Graph n) : Prop :=
  ¬ ∃ M, IsNontrivialModule G M

theorem isModule_compl {n : Nat} (G : Graph n) {M : Fin n → Prop} :
    IsModule G.compl M ↔ IsModule G M := by
  constructor <;> intro h u v w hu hv hw
  · have hwu : w ≠ u := fun he => hw (he ▸ hu)
    have hwv : w ≠ v := fun he => hw (he ▸ hv)
    have := h u v w hu hv hw
    simp [compl, hwu, hwv] at this
    exact this
  · have hwu : w ≠ u := fun he => hw (he ▸ hu)
    have hwv : w ≠ v := fun he => hw (he ▸ hv)
    simp [compl, hwu, hwv, h u v w hu hv hw]

theorem isPrime_compl {n : Nat} (G : Graph n) : IsPrime G.compl ↔ IsPrime G := by
  simp only [IsPrime, IsNontrivialModule, isModule_compl]

/-- Reachability (connectivity) in `G`. -/
inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop
  | refl (x : Fin n) : Reach G x x
  | step {x y z : Fin n} : Reach G x y → G.adj y z = true → Reach G x z

theorem reach_trans {n : Nat} {G : Graph n} {x y z : Fin n}
    (h1 : Reach G x y) (h2 : Reach G y z) : Reach G x z := by
  induction h2 with
  | refl => exact h1
  | step _ hadj ih => exact Reach.step ih hadj

theorem reach_symm {n : Nat} {G : Graph n} {x y : Fin n} (h : Reach G x y) : Reach G y x := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih =>
    apply reach_trans (Reach.step (Reach.refl _) (by rw [G.symm]; exact hadj)) ih

def IsConnected {n : Nat} (G : Graph n) : Prop :=
  ∀ x y : Fin n, Reach G x y

theorem prime_connected {n : Nat} (G : Graph n) (hn : 3 ≤ n) (hp : IsPrime G) :
    IsConnected G := by
  intro x y
  apply Classical.byContradiction
  intro hnr
  let M : Fin n → Prop := fun z => Reach G x z
  have hmod : IsModule G M := by
    intro u v w hu hv hw
    have hwu : G.adj w u = false := by
      cases h : G.adj w u
      · rfl
      · exfalso; apply hw; exact Reach.step hu (by rw [G.symm]; exact h)
    have hwv : G.adj w v = false := by
      cases h : G.adj w v
      · rfl
      · exfalso; apply hw; exact Reach.step hv (by rw [G.symm]; exact h)
    rw [hwu, hwv]
  by_cases hex : ∃ u, u ≠ x ∧ M u
  · rcases hex with ⟨u, hux, hu⟩
    exact hp ⟨M, hmod, ⟨x, u, Ne.symm hux, Reach.refl x, hu⟩, ⟨y, hnr⟩⟩
  · let M' : Fin n → Prop := fun z => z ≠ x
    have hmod' : IsModule G M' := by
      intro u v w hu hv hw
      have hwx : w = x := Classical.byContradiction (fun h => hw h)
      rw [hwx]
      have hxu : G.adj x u = false := by
        cases h : G.adj x u
        · rfl
        · exfalso; exact hex ⟨u, hu, Reach.step (Reach.refl x) h⟩
      have hxv : G.adj x v = false := by
        cases h : G.adj x v
        · rfl
        · exfalso; exact hex ⟨v, hv, Reach.step (Reach.refl x) h⟩
      rw [hxu, hxv]
    have htwo : ∃ a b : Fin n, a ≠ b ∧ a ≠ x ∧ b ≠ x := by
      by_cases h0 : x.val = 0
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro h; simp [Fin.ext_iff] at h,
          by intro h; have hv : (1 : Nat) = x.val := congrArg Fin.val h; omega,
          by intro h; have hv : (2 : Nat) = x.val := congrArg Fin.val h; omega⟩
      · by_cases h1 : x.val = 1
        · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by intro h; simp [Fin.ext_iff] at h,
            by intro h; have hv : (0 : Nat) = x.val := congrArg Fin.val h; omega,
            by intro h; have hv : (2 : Nat) = x.val := congrArg Fin.val h; omega⟩
        · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h,
            by intro h; have hv : (0 : Nat) = x.val := congrArg Fin.val h; omega,
            by intro h; have hv : (1 : Nat) = x.val := congrArg Fin.val h; omega⟩
    rcases htwo with ⟨a, b, hab, hax, hbx⟩
    exact hp ⟨M', hmod', ⟨a, b, hab, hax, hbx⟩, ⟨x, fun h => h rfl⟩⟩

/-! ### Part 1: Modular Decomposition Root Theorem -/

theorem module_union {n : Nat} {G : Graph n} {M1 M2 : Fin n → Prop}
    (h1 : IsModule G M1) (h2 : IsModule G M2) (hinter : ∃ z, M1 z ∧ M2 z) :
    IsModule G (fun x => M1 x ∨ M2 x) := by
  rcases hinter with ⟨z, hz1, hz2⟩
  intro u v w hu hv hw
  have hw1 : ¬ M1 w := fun h => hw (Or.inl h)
  have hw2 : ¬ M2 w := fun h => hw (Or.inr h)
  have hwu : G.adj w u = G.adj w z := by
    rcases hu with hu1 | hu2
    · exact h1 u z w hu1 hz1 hw1
    · exact h2 u z w hu2 hz2 hw2
  have hwv : G.adj w v = G.adj w z := by
    rcases hv with hv1 | hv2
    · exact h1 v z w hv1 hz1 hw1
    · exact h2 v z w hv2 hz2 hw2
  rw [hwu, hwv]

theorem proper_module_union_proper {n : Nat} {G : Graph n}
    (hconn : IsConnected G) (hcconn : IsConnected G.compl)
    {M1 M2 : Fin n → Prop}
    (h1 : IsProperModule G M1) (h2 : IsProperModule G M2)
    (hinter : ∃ z, M1 z ∧ M2 z) :
    ∃ w, ¬ (M1 w ∨ M2 w) := by
  apply Classical.byContradiction
  intro hall
  have hcov : ∀ x, M1 x ∨ M2 x := fun x => Classical.byContradiction fun hn => hall ⟨x, hn⟩
  rcases h1 with ⟨hm1, _, ⟨b0, hb0_not1⟩⟩
  rcases h2 with ⟨hm2, _, ⟨a0, ha0_not2⟩⟩
  rcases hinter with ⟨c0, hc0_1, hc0_2⟩
  have ha0_1 : M1 a0 := (hcov a0).resolve_right ha0_not2
  have hb0_2 : M2 b0 := (hcov b0).resolve_left hb0_not1
  have hcut : ∀ a y, ¬ M2 a → M2 y → G.adj a y = G.adj a0 b0 := by
    intro a y ha_not2 hy2
    have ha_1 : M1 a := (hcov a).resolve_right ha_not2
    have h1a : G.adj a y = G.adj a b0 := hm2 y b0 a hy2 hb0_2 ha_not2
    have h2a : G.adj b0 a = G.adj b0 c0 := hm1 a c0 b0 ha_1 hc0_1 hb0_not1
    have h3a : G.adj b0 a0 = G.adj b0 c0 := hm1 a0 c0 b0 ha0_1 hc0_1 hb0_not1
    rw [h1a, G.symm a b0, h2a, ← h3a, G.symm]
  cases hval : G.adj a0 b0 with
  | false =>
    have hreach := hconn a0 b0
    have hstay : ∀ x, Reach G a0 x → ¬ M2 x := by
      intro x hr
      induction hr with
      | refl => exact ha0_not2
      | step _ hadj ih =>
        intro hz2
        have := hcut _ _ ih hz2
        rw [hval] at this; rw [this] at hadj; cases hadj
    exact hstay b0 hreach hb0_2
  | true =>
    have hreach := hcconn a0 b0
    have hstay : ∀ x, Reach G.compl a0 x → ¬ M2 x := by
      intro x hr
      induction hr with
      | refl => exact ha0_not2
      | @step y z _ hadj ih =>
        intro hz2
        have hne : y ≠ z := fun heq => ih (heq ▸ hz2)
        have hc := (compl_adj_iff G hne).mp hadj
        have := hcut y z ih hz2
        rw [hval] at this; rw [this] at hc; cases hc
    exact hstay b0 hreach hb0_2

def maxMod {n : Nat} (G : Graph n) (x : Fin n) (y : Fin n) : Prop :=
  ∃ M, IsProperModule G M ∧ M x ∧ M y

theorem maxMod_isProperModule {n : Nat} {G : Graph n}
    (hn : 2 ≤ n) (hconn : IsConnected G) (hcconn : IsConnected G.compl) (x : Fin n) :
    IsProperModule G (maxMod G x) := by
  have hfin : ∀ L : List (Fin n),
      ∃ M, IsProperModule G M ∧ M x ∧ ∀ y ∈ L, maxMod G x y → M y := by
    intro L
    induction L with
    | nil =>
      let S : Fin n → Prop := fun z => z = x
      have hne : ∃ w : Fin n, w ≠ x := by
        by_cases hx : x.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : Nat) = x.val := congrArg Fin.val h; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : Nat) = x.val := congrArg Fin.val h; omega⟩
      rcases hne with ⟨w, hwx⟩
      refine ⟨S, ⟨fun u v z hu hv _ => by rw [hu, hv], ⟨x, rfl⟩, ⟨w, hwx⟩⟩, rfl,
        fun _ h => by cases h⟩
    | cons a as ih =>
      rcases ih with ⟨M, hM, hMx, hsub⟩
      by_cases ha : maxMod G x a
      · rcases ha with ⟨Ma, hMa, hMax, hMaa⟩
        have hUmod : IsModule G (fun z => M z ∨ Ma z) :=
          module_union hM.1 hMa.1 ⟨x, hMx, hMax⟩
        have hUprop : ∃ w, ¬ (M w ∨ Ma w) :=
          proper_module_union_proper hconn hcconn hM hMa ⟨x, hMx, hMax⟩
        refine ⟨fun z => M z ∨ Ma z, ⟨hUmod, ⟨x, Or.inl hMx⟩, hUprop⟩, Or.inl hMx, ?_⟩
        intro y hy hmy
        rcases List.mem_cons.mp hy with rfl | hyas
        · exact Or.inr hMaa
        · exact Or.inl (hsub y hyas hmy)
      · refine ⟨M, hM, hMx, ?_⟩
        intro y hy hmy
        rcases List.mem_cons.mp hy with rfl | hyas
        · exact absurd hmy ha
        · exact hsub y hyas hmy
  rcases hfin (List.finRange n) with ⟨M, hM, hMx, hsub⟩
  have heq : ∀ y, maxMod G x y ↔ M y := by
    intro y
    constructor
    · exact hsub y (List.mem_finRange y)
    · intro hy; exact ⟨M, hM, hMx, hy⟩
  refine ⟨fun u v w hu hv hw => hM.1 u v w ((heq u).mp hu) ((heq v).mp hv) (fun h => hw ((heq w).mpr h)),
    ⟨x, (heq x).mpr hMx⟩, ?_⟩
  rcases hM.2.2 with ⟨w, hw⟩
  exact ⟨w, fun h => hw ((heq w).mp h)⟩

theorem maxMod_refl {n : Nat} {G : Graph n} (hn : 2 ≤ n) (x : Fin n) : maxMod G x x := by
  have hne : ∃ w : Fin n, w ≠ x := by
    by_cases hx : x.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : Nat) = x.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : Nat) = x.val := congrArg Fin.val h; omega⟩
  rcases hne with ⟨w, hwx⟩
  exact ⟨fun z => z = x, ⟨fun u v _ hu hv _ => by subst hu; subst hv; rfl, ⟨x, rfl⟩, ⟨w, hwx⟩⟩, rfl, rfl⟩

theorem maxMod_symm {n : Nat} {G : Graph n} {x y : Fin n} (h : maxMod G x y) : maxMod G y x := by
  rcases h with ⟨M, hM, hx, hy⟩
  exact ⟨M, hM, hy, hx⟩

theorem maxMod_trans {n : Nat} {G : Graph n}
    (hconn : IsConnected G) (hcconn : IsConnected G.compl)
    {x y z : Fin n} (h1 : maxMod G x y) (h2 : maxMod G y z) : maxMod G x z := by
  rcases h1 with ⟨M1, hM1, hx1, hy1⟩
  rcases h2 with ⟨M2, hM2, hy2, hz2⟩
  exact ⟨fun u => M1 u ∨ M2 u,
    ⟨module_union hM1.1 hM2.1 ⟨y, hy1, hy2⟩, ⟨x, Or.inl hx1⟩,
     proper_module_union_proper hconn hcconn hM1 hM2 ⟨y, hy1, hy2⟩⟩,
    Or.inl hx1, Or.inr hz2⟩

/-! ### Part 2: Chains & Brignall–Mandrick–Vatter's Proof of Gallai's Theorem -/

/-- Edge forcing step `e1 ∧ e2` on ordered pairs representing undirected edges. -/
def ForcingStep {n : Nat} (G : Graph n) (e1 e2 : Fin n × Fin n) : Prop :=
  G.adj e1.1 e1.2 = true ∧ G.adj e2.1 e2.2 = true ∧
  ((e1.1 = e2.1 ∧ e1.2 = e2.2) ∨
   (e1.1 = e2.2 ∧ e1.2 = e2.1) ∨
   (e1.1 = e2.1 ∧ G.adj e1.2 e2.2 = false) ∨
   (e1.1 = e2.2 ∧ G.adj e1.2 e2.1 = false) ∨
   (e1.2 = e2.1 ∧ G.adj e1.1 e2.2 = false) ∨
   (e1.2 = e2.2 ∧ G.adj e1.1 e2.1 = false))

inductive SameEdgeClass {n : Nat} (G : Graph n) : Fin n × Fin n → Fin n × Fin n → Prop
  | refl {e : Fin n × Fin n} : G.adj e.1 e.2 = true → SameEdgeClass G e e
  | step {e1 e2 e3 : Fin n × Fin n} :
      SameEdgeClass G e1 e2 → ForcingStep G e2 e3 → SameEdgeClass G e1 e3

theorem sameEdgeClass_trans {n : Nat} {G : Graph n} {e1 e2 e3 : Fin n × Fin n}
    (h1 : SameEdgeClass G e1 e2) (h2 : SameEdgeClass G e2 e3) :
    SameEdgeClass G e1 e3 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact SameEdgeClass.step ih hs

theorem forcingStep_symm {n : Nat} {G : Graph n} {e1 e2 : Fin n × Fin n}
    (h : ForcingStep G e1 e2) : ForcingStep G e2 e1 := by
  rcases h with ⟨h1, h2, hdisj⟩
  refine ⟨h2, h1, ?_⟩
  rcases hdisj with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; exact ⟨a.symm, b.symm⟩
  · right; left; exact ⟨b.symm, a.symm⟩
  · right; right; left; exact ⟨a.symm, by rw [G.symm]; exact b⟩
  · right; right; right; right; left; exact ⟨a.symm, by rw [G.symm]; exact b⟩
  · right; right; right; left; exact ⟨a.symm, by rw [G.symm]; exact b⟩
  · right; right; right; right; right; exact ⟨a.symm, by rw [G.symm]; exact b⟩

theorem sameEdgeClass_symm {n : Nat} {G : Graph n} {e1 e2 : Fin n × Fin n}
    (h : SameEdgeClass G e1 e2) : SameEdgeClass G e2 e1 := by
  induction h with
  | refl h1 => exact SameEdgeClass.refl h1
  | step _ hs ih =>
    exact sameEdgeClass_trans
      (SameEdgeClass.step (SameEdgeClass.refl hs.2.1) (forcingStep_symm hs)) ih

theorem sameEdgeClass_swap {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v = true) :
    SameEdgeClass G (u, v) (v, u) :=
  SameEdgeClass.step (SameEdgeClass.refl h)
    ⟨h, by rw [G.symm]; exact h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem sameEdgeClass_p3 {n : Nat} {G : Graph n} {a b c : Fin n}
    (hab : G.adj a b = true) (hbc : G.adj b c = true) (hac : G.adj a c = false) :
    SameEdgeClass G (a, b) (b, c) :=
  SameEdgeClass.step (SameEdgeClass.refl hab)
    ⟨hab, hbc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hac⟩))))⟩

theorem sameEdgeClass_p3_left {n : Nat} {G : Graph n} {a b c : Fin n}
    (hab : G.adj a b = true) (hac : G.adj a c = true) (hbc : G.adj b c = false) :
    SameEdgeClass G (a, b) (a, c) :=
  SameEdgeClass.step (SameEdgeClass.refl hab)
    ⟨hab, hac, Or.inr (Or.inr (Or.inl ⟨rfl, hbc⟩))⟩

theorem sameEdgeClass_p3_right {n : Nat} {G : Graph n} {a b c : Fin n}
    (hac : G.adj a c = true) (hbc : G.adj b c = true) (hab : G.adj a b = false) :
    SameEdgeClass G (a, c) (b, c) :=
  SameEdgeClass.step (SameEdgeClass.refl hac)
    ⟨hac, hbc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hab⟩))))⟩

/-- A chain (Chudnovsky–Kim–Oum–Seymour): `m ≥ 2` distinct vertices where each `L[i]` (`i ≥ 2`)
    is pendant or co-pendant relative to `L[0..i-1]`. -/
def IsChain {n : Nat} (G : Graph n) (L : List (Fin n)) : Prop :=
  2 ≤ L.length ∧
  L.Nodup ∧
  ∀ (i : Nat) (hi : i < L.length), 2 ≤ i →
    let pi := L[i]'hi
    let prev := L[i - 1]'(by omega)
    (G.adj pi prev = true ∧ ∀ (j : Nat) (hj : j < i - 1), G.adj pi (L[j]'(by omega)) = false) ∨
    (G.adj pi prev = false ∧ ∀ (j : Nat) (hj : j < i - 1), G.adj pi (L[j]'(by omega)) = true)

theorem isChain_take {n : Nat} {G : Graph n} {L : List (Fin n)} (hL : IsChain G L)
    {k : Nat} (hk2 : 2 ≤ k) (hkL : k ≤ L.length) : IsChain G (L.take k) := by
  have hlen : (L.take k).length = k := by simp [List.length_take, Nat.min_eq_left hkL]
  refine ⟨by omega, hL.2.1.sublist (List.take_sublist k L), ?_⟩
  intro i hi hi2
  have hiL : i < L.length := by omega
  have h1 : (L.take k)[i]'hi = L[i]'hiL := List.getElem_take
  have h2 : (L.take k)[i - 1]'(by omega) = L[i - 1]'(by omega) := List.getElem_take
  dsimp only
  rw [h1, h2]
  have hstep := hL.2.2 i hiL hi2
  dsimp only at hstep
  rcases hstep with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; refine ⟨ha, fun j hj => ?_⟩
    rw [List.getElem_take]
    exact hb j hj
  · right; refine ⟨ha, fun j hj => ?_⟩
    rw [List.getElem_take]
    exact hb j hj

theorem isChain_append {n : Nat} {G : Graph n} {L : List (Fin n)} (hL : IsChain G L)
    {z : Fin n} (hz : z ∉ L)
    (hstep :
      (G.adj z (L[L.length - 1]'(by have := hL.1; omega)) = true ∧
        ∀ (j : Nat) (hj : j < L.length - 1), G.adj z (L[j]'(by omega)) = false) ∨
      (G.adj z (L[L.length - 1]'(by have := hL.1; omega)) = false ∧
        ∀ (j : Nat) (hj : j < L.length - 1), G.adj z (L[j]'(by omega)) = true)) :
    IsChain G (L ++ [z]) := by
  have hlen : (L ++ [z]).length = L.length + 1 := by simp
  have hnd : (L ++ [z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL.2.1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb
    subst hb; subst heq; exact hz ha
  refine ⟨by have := hL.1; omega, hnd, ?_⟩
  intro i hi hi2
  by_cases hil : i < L.length
  · dsimp only
    rw [List.getElem_append_left hil, List.getElem_append_left (by omega)]
    have hs := hL.2.2 i hil hi2
    dsimp only at hs
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; refine ⟨ha, fun j hj => ?_⟩
      rw [List.getElem_append_left (by omega)]
      exact hb j hj
    · right; refine ⟨ha, fun j hj => ?_⟩
      rw [List.getElem_append_left (by omega)]
      exact hb j hj
  · have hieq : i = L.length := by omega
    subst hieq
    dsimp only
    have hlast : (L ++ [z])[L.length]'hi = z := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    have hprev : (L ++ [z])[L.length - 1]'(by omega) = L[L.length - 1]'(by have := hL.1; omega) :=
      List.getElem_append_left (by have := hL.1; omega)
    rw [hlast, hprev]
    rcases hstep with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; refine ⟨ha, fun j hj => ?_⟩
      rw [List.getElem_append_left (by omega)]
      exact hb j hj
    · right; refine ⟨ha, fun j hj => ?_⟩
      rw [List.getElem_append_left (by omega)]
      exact hb j hj

/-- Proposition 2.4 (Chudnovsky–Kim–Oum–Seymour / Brignall–Mandrick–Vatter):
    In a prime graph, for any three distinct vertices `u, v, w`, there is a chain
    starting with `u, v` and ending with `w`. -/
theorem prime_chains_exist {n : Nat} (G : Graph n) (hp : IsPrime G)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ L : List (Fin n), IsChain G L ∧
      ∃ (h0 : 0 < L.length) (h1 : 1 < L.length),
        L[0]'h0 = u ∧ L[1]'h1 = v ∧ L[L.length - 1]'(by omega) = w := by
  let R : Fin n → Prop := fun x =>
    ∃ L : List (Fin n), IsChain G L ∧
      (∃ (h0 : 0 < L.length) (h1 : 1 < L.length), L[0]'h0 = u ∧ L[1]'h1 = v) ∧ x ∈ L
  have h2chain : IsChain G [u, v] := by
    refine ⟨by simp, ?_, fun i hi hi2 => by simp at hi; omega⟩
    rw [List.nodup_cons, List.mem_singleton]
    exact ⟨huv, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  have huR : R u := ⟨[u, v], h2chain, ⟨by simp, by simp, rfl, rfl⟩, by simp⟩
  have hvR : R v := ⟨[u, v], h2chain, ⟨by simp, by simp, rfl, rfl⟩, by simp⟩
  have hR_mod : IsModule G R := by
    have hag : ∀ z, ¬ R z → ∀ x, R x → G.adj z x = G.adj z u := by
      intro z hz x ⟨L, hL, ⟨h0, h1, hL0, hL1⟩, hxL⟩
      have hpref : ∀ k, ∀ (j : Nat) (hj : j < L.length), j ≤ k → G.adj z (L[j]'hj) = G.adj z u := by
        intro k
        induction k with
        | zero =>
          intro j hj hjk
          have : j = 0 := by omega
          subst this; rw [hL0]
        | succ k ih =>
          intro j hj hjk
          by_cases hle : j ≤ k
          · exact ih j hj hle
          · have hjeq : j = k + 1 := by omega
            subst hjeq
            by_cases hval : G.adj z (L[k + 1]'hj) = G.adj z u
            · exact hval
            · exfalso
              apply hz
              have hk2 : 2 ≤ k + 2 := by omega
              have hkL : k + 2 ≤ L.length := by omega
              let P := L.take (k + 2)
              have hP : IsChain G P := isChain_take hL hk2 hkL
              have hPlen : P.length = k + 2 := by simp [P, List.length_take, Nat.min_eq_left hkL]
              have hzP : z ∉ P := fun hmem =>
                hz ⟨L, hL, ⟨h0, h1, hL0, hL1⟩, (List.take_sublist (k + 2) L).subset hmem⟩
              have hlast : P[P.length - 1]'(by omega) = L[k + 1]'hj := by
                have hidx : P.length - 1 = k + 1 := by omega
                simp only [P, hidx, List.getElem_take]
              have hstep :
                  (G.adj z (P[P.length - 1]'(by omega)) = true ∧
                    ∀ (j : Nat) (hj' : j < P.length - 1), G.adj z (P[j]'(by omega)) = false) ∨
                  (G.adj z (P[P.length - 1]'(by omega)) = false ∧
                    ∀ (j : Nat) (hj' : j < P.length - 1), G.adj z (P[j]'(by omega)) = true) := by
                rw [hlast]
                cases hzu : G.adj z u with
                | false =>
                  left
                  have htrue : G.adj z (L[k + 1]'hj) = true := by
                    cases h : G.adj z (L[k + 1]'hj)
                    · exfalso; exact hval (h.trans hzu.symm)
                    · rfl
                  refine ⟨htrue, fun j hj' => ?_⟩
                  have hjL : j < L.length := by omega
                  have hPj : P[j]'(by omega) = L[j]'hjL := List.getElem_take
                  rw [hPj, ih j hjL (by omega), hzu]
                | true =>
                  right
                  have hfalse : G.adj z (L[k + 1]'hj) = false := by
                    cases h : G.adj z (L[k + 1]'hj)
                    · rfl
                    · exfalso; exact hval (h.trans hzu.symm)
                  refine ⟨hfalse, fun j hj' => ?_⟩
                  have hjL : j < L.length := by omega
                  have hPj : P[j]'(by omega) = L[j]'hjL := List.getElem_take
                  rw [hPj, ih j hjL (by omega), hzu]
              have hP0 : (P ++ [z])[0]'(by simp) = u := by
                rw [List.getElem_append_left (by omega)]
                simp [P, hL0]
              have hP1 : (P ++ [z])[1]'(by simp; omega) = v := by
                rw [List.getElem_append_left (by omega)]
                simp [P, hL1]
              exact ⟨P ++ [z], isChain_append hP hzP hstep,
                ⟨by simp, by simp; omega, hP0, hP1⟩, by simp⟩
      rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
      exact hpref i i hi (Nat.le_refl i)
    intro a b z ha hb hz
    rw [hag z hz a ha, hag z hz b hb]
  have hwR : R w := by
    apply Classical.byContradiction
    intro hnw
    exact hp ⟨R, hR_mod, ⟨u, v, huv, huR, hvR⟩, ⟨w, hnw⟩⟩
  rcases hwR with ⟨L, hL, ⟨h0, h1, hL0, hL1⟩, hwL⟩
  rcases List.getElem_of_mem hwL with ⟨idx, hidx, hLidx⟩
  have hidx2 : 2 ≤ idx := by
    apply Classical.byContradiction
    intro hlt
    have h01 : idx = 0 ∨ idx = 1 := by omega
    rcases h01 with rfl | rfl
    · exact huw (hL0.symm.trans hLidx)
    · exact hvw (hL1.symm.trans hLidx)
  let P := L.take (idx + 1)
  have hP : IsChain G P := isChain_take hL (by omega) (by omega)
  have hPlen : P.length = idx + 1 := by
    simp [P, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ L.length)]
  refine ⟨P, hP, by omega, by omega, ?_, ?_, ?_⟩
  · simp [P, hL0]
  · simp [P, hL1]
  · have : P.length - 1 = idx := by omega
    simp only [P, this, List.getElem_take, hLidx]

/-- Lemma 3.1 of Brignall–Mandrick–Vatter:
    In a chain `L` with `L[0] ~ L[1]`, there exists `s < m - 1` such that
    `L[s] ~ L[m - 1]` and `(L[s], L[m - 1])` is in the same edge class as `(L[0], L[1])`. -/
theorem chain_p1p2_pspm {n : Nat} {G : Graph n} {L : List (Fin n)} (hL : IsChain G L)
    (h01 : G.adj (L[0]'(by have := hL.1; omega)) (L[1]'(by have := hL.1; omega)) = true) :
    ∀ m, 2 ≤ m → m ≤ L.length →
      ∃ s, ∃ (hs : s + 1 < m) (hm1 : m - 1 < L.length),
        G.adj (L[s]'(by omega)) (L[m - 1]'hm1) = true ∧
        SameEdgeClass G (L[0]'(by have := hL.1; omega), L[1]'(by have := hL.1; omega))
                        (L[s]'(by omega), L[m - 1]'hm1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hm2 hmL
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨0, by omega, by omega, h01, SameEdgeClass.refl h01⟩
    · have hm_ge2 : 2 ≤ m := by omega
      rcases ih hm_ge2 (by omega) with ⟨s, hs_lt, hmlt, hadj_sm, hclass⟩
      have hstep := hL.2.2 m (by omega) hm_ge2
      dsimp only at hstep
      rcases hstep with ⟨hpend, hnonadj⟩ | ⟨hcopend, hadj_all⟩
      · have hns : G.adj (L[s]'(by omega)) (L[m]'(by omega)) = false := by
          rw [G.symm]; exact hnonadj s (by omega)
        have hforce : SameEdgeClass G (L[s]'(by omega), L[m - 1]'hmlt)
                                      (L[m - 1]'hmlt, L[m]'(by omega)) :=
          sameEdgeClass_p3 hadj_sm (by rw [G.symm]; exact hpend) hns
        exact ⟨m - 1, by omega, by omega, by rw [G.symm]; exact hpend, sameEdgeClass_trans hclass hforce⟩
      · have hadj_sm' : G.adj (L[s]'(by omega)) (L[m]'(by omega)) = true := by
          rw [G.symm]; exact hadj_all s (by omega)
        have hforce : SameEdgeClass G (L[s]'(by omega), L[m - 1]'hmlt)
                                      (L[s]'(by omega), L[m]'(by omega)) :=
          sameEdgeClass_p3_left hadj_sm hadj_sm' (by rw [G.symm]; exact hcopend)
        exact ⟨s, by omega, by omega, hadj_sm', sameEdgeClass_trans hclass hforce⟩

/-- Lemma 3.2 of Brignall–Mandrick–Vatter:
    If `L` is a chain with `L[0], L[1], L[last]` forming a `K_3`, then either
    `(L[0], L[last])` or `(L[1], L[last])` lies in the same edge class as `(L[0], L[1])`. -/
theorem chain_triangle {n : Nat} {G : Graph n} {L : List (Fin n)} (hL : IsChain G L)
    (h01 : G.adj (L[0]'(by have := hL.1; omega)) (L[1]'(by have := hL.1; omega)) = true)
    (h0m : G.adj (L[0]'(by have := hL.1; omega)) (L[L.length - 1]'(by have := hL.1; omega)) = true)
    (h1m : G.adj (L[1]'(by have := hL.1; omega)) (L[L.length - 1]'(by have := hL.1; omega)) = true) :
    SameEdgeClass G (L[0]'(by have := hL.1; omega), L[1]'(by have := hL.1; omega))
                    (L[0]'(by have := hL.1; omega), L[L.length - 1]'(by have := hL.1; omega)) ∨
    SameEdgeClass G (L[0]'(by have := hL.1; omega), L[1]'(by have := hL.1; omega))
                    (L[1]'(by have := hL.1; omega), L[L.length - 1]'(by have := hL.1; omega)) := by
  have hm2 : 2 ≤ L.length := hL.1
  have hlen4 : 4 ≤ L.length := by
    apply Classical.byContradiction
    intro hlt
    have hcases : L.length = 2 ∨ L.length = 3 := by omega
    rcases hcases with h2 | h3
    · have := h1m; have hidx : L.length - 1 = 1 := by omega
      simp only [hidx, G.irrefl] at this; cases this
    · have hstep := hL.2.2 2 (by omega) (by omega)
      dsimp only at hstep
      have hidx : L.length - 1 = 2 := by omega
      have ha0 : G.adj (L[2]'(by omega)) (L[0]'(by omega)) = true := by
        rw [G.symm]; simpa [hidx] using h0m
      have ha1 : G.adj (L[2]'(by omega)) (L[1]'(by omega)) = true := by
        rw [G.symm]; simpa [hidx] using h1m
      rcases hstep with ⟨_, hno⟩ | ⟨hno, _⟩
      · have := hno 0 (by omega); rw [ha0] at this; cases this
      · rw [ha1] at hno; cases hno
  have hlast_adj : ∀ (j : Nat) (hj : j < L.length - 2),
      G.adj (L[j]'(by omega)) (L[L.length - 1]'(by omega)) = true := by
    have hstep := hL.2.2 (L.length - 1) (by omega) (by omega)
    dsimp only at hstep
    rcases hstep with ⟨_, hno⟩ | ⟨_, hall⟩
    · exfalso
      have h0f := hno 0 (by omega)
      rw [G.symm] at h0f
      rw [h0m] at h0f; cases h0f
    · intro j hj
      rw [G.symm]
      exact hall j (by omega)
  have hdesc : ∀ j, ∀ (hj : j < L.length - 2),
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[j]'(by omega), L[L.length - 1]'(by omega)) →
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[0]'(by omega), L[L.length - 1]'(by omega)) ∨
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[1]'(by omega), L[L.length - 1]'(by omega)) := by
    intro j
    refine Nat.strongRecOn (motive := fun j => ∀ (hj : j < L.length - 2),
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[j]'(by omega), L[L.length - 1]'(by omega)) →
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[0]'(by omega), L[L.length - 1]'(by omega)) ∨
      SameEdgeClass G (L[0]'(by omega), L[1]'(by omega))
                      (L[1]'(by omega), L[L.length - 1]'(by omega))) j ?_
    intro j ih hj hcl
    by_cases hj2 : j < 2
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl hcl
      · exact Or.inr hcl
    · have hstep := hL.2.2 j (by omega) (by omega)
      dsimp only at hstep
      have hex_nonadj : ∃ i, ∃ (hi : i < j), G.adj (L[j]'(by omega)) (L[i]'(by omega)) = false := by
        rcases hstep with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact ⟨0, by omega, hno 0 (by omega)⟩
        · exact ⟨j - 1, by omega, hno⟩
      rcases hex_nonadj with ⟨i, hij, hji_false⟩
      have hforce : SameEdgeClass G (L[j]'(by omega), L[L.length - 1]'(by omega))
                                    (L[i]'(by omega), L[L.length - 1]'(by omega)) :=
        sameEdgeClass_p3_right (hlast_adj j hj) (hlast_adj i (by omega)) hji_false
      exact ih i hij (by omega) (sameEdgeClass_trans hcl hforce)
  rcases chain_p1p2_pspm hL h01 L.length hm2 (Nat.le_refl _) with ⟨s, hs_lt, _, hadj_sm, hclass⟩
  have hs_lt2 : s < L.length - 2 := by
    apply Classical.byContradiction
    intro hge
    have hseq : s = L.length - 2 := by omega
    subst hseq
    have hstep := hL.2.2 (L.length - 1) (by omega) (by omega)
    dsimp only at hstep
    rcases hstep with ⟨_, hno⟩ | ⟨hcop, _⟩
    · have h0f := hno 0 (by omega); rw [G.symm] at h0f; rw [h0m] at h0f; cases h0f
    · have hidx : L.length - 1 - 1 = L.length - 2 := by omega
      have hcop2 : G.adj (L[L.length - 1]'(by omega)) (L[L.length - 2]'(by omega)) = false := by
        simpa [hidx] using hcop
      rw [G.symm, hadj_sm] at hcop2; cases hcop2
  exact hdesc s hs_lt2 hclass

/-- Gallai's Theorem (1967), via Brignall–Mandrick–Vatter's chains proof:
    In any prime graph `G`, any two edges belong to the same edge forcing class. -/
theorem gallai_prime_single_edge_class {n : Nat} (G : Graph n) (hp : IsPrime G)
    {a b c d : Fin n} (hab : G.adj a b = true) (hcd : G.adj c d = true) :
    SameEdgeClass G (a, b) (c, d) := by
  -- Step 1: Any two incident edges `(u, v)` and `(v, w)` are in the same edge class!
  have hinc : ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true →
      SameEdgeClass G (u, v) (v, w) := by
    intro u v w huv hvw
    by_cases huw_eq : u = w
    · subst huw_eq; exact sameEdgeClass_swap huv
    · cases huw : G.adj u w with
      | false => exact sameEdgeClass_p3 huv hvw huw
      | true =>
        -- `u, v, w` form a `K_3`! Apply chains twice!
        have huv_ne : u ≠ v := G.adj_ne huv
        have hvw_ne : v ≠ w := G.adj_ne hvw
        rcases prime_chains_exist G hp huv_ne huw_eq hvw_ne with ⟨L1, hL1, h10, h11, hL10, hL11, hL1m⟩
        have htri1 := chain_triangle hL1 (by rw [hL10, hL11]; exact huv)
          (by rw [hL10, hL1m]; exact huw) (by rw [hL11, hL1m]; exact hvw)
        rw [hL10, hL11, hL1m] at htri1
        rcases htri1 with huw_cl | hvw_cl
        · -- We have `(u, v) ~ (u, w)`. Now get chain starting `v, w` ending `u`!
          rcases prime_chains_exist G hp hvw_ne (Ne.symm huv_ne) (Ne.symm huw_eq) with
            ⟨L2, hL2, h20, h21, hL20, hL21, hL2m⟩
          have htri2 := chain_triangle hL2 (by rw [hL20, hL21]; exact hvw)
            (by rw [hL20, hL2m, G.symm]; exact huv) (by rw [hL21, hL2m, G.symm]; exact huw)
          rw [hL20, hL21, hL2m] at htri2
          rcases htri2 with hvu_cl | hwu_cl
          · exact sameEdgeClass_symm (sameEdgeClass_trans hvu_cl (sameEdgeClass_swap (by rw [G.symm]; exact huv)))
          · exact sameEdgeClass_trans huw_cl
              (sameEdgeClass_trans (sameEdgeClass_swap huw) (sameEdgeClass_symm hwu_cl))
        · exact hvw_cl
  -- Step 2: Since `G` has an edge, `n ≥ 2`. If `n = 2`, only one undirected edge exists.
  by_cases hn3 : 3 ≤ n
  · -- `G` is connected, so induct along a path from `b` to `c`!
    have hreach := prime_connected G hn3 hp b c
    have hpath : ∀ x, Reach G b x → ∀ y, G.adj x y = true → SameEdgeClass G (a, b) (x, y) := by
      intro x hr
      induction hr with
      | refl => intro y hby; exact hinc a b y hab hby
      | step _ hpq ih =>
        intro y hqy
        exact sameEdgeClass_trans (ih _ hpq) (hinc _ _ y hpq hqy)
    exact hpath c hreach d hcd
  · have hab_ne : a ≠ b := G.adj_ne hab
    have hcd_ne : c ≠ d := G.adj_ne hcd
    have hcases : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
      have h1 : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
      have h2 : c.val ≠ d.val := fun h => hcd_ne (Fin.ext h)
      by_cases hac : a.val = c.val
      · left; exact ⟨Fin.ext hac, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SameEdgeClass.refl hab
    · exact sameEdgeClass_swap hab

/-! ### Part 3: Unique Transitive Orientation & Prime Permutation Graph Symmetries -/

/-- A transitive orientation `F : Fin n → Fin n → Prop` of `G`. -/
structure TransOri {n : Nat} (G : Graph n) where
  rel : Fin n → Fin n → Prop
  asymm : ∀ x y, rel x y → ¬ rel y x
  covers : ∀ x y, G.adj x y = true ↔ (rel x y ∨ rel y x)
  trans : ∀ x y z, rel x y → rel y z → rel x z

theorem transOri_step_preserves_agree {n : Nat} {G : Graph n} (F1 F2 : TransOri G)
    {e1 e2 : Fin n × Fin n} (hs : ForcingStep G e1 e2)
    (hag : ∀ u v, (u = e1.1 ∧ v = e1.2) ∨ (u = e1.2 ∧ v = e1.1) → (F1.rel u v ↔ F2.rel u v)) :
    ∀ u v, (u = e2.1 ∧ v = e2.2) ∨ (u = e2.2 ∧ v = e2.1) → (F1.rel u v ↔ F2.rel u v) := by
  -- Helper: on any P3 `p ~ q ~ r` with `p ≁ r`, agreement on `(p, q)` implies agreement on `(q, r)`!
  have hp3 : ∀ p q r, G.adj p q = true → G.adj q r = true → G.adj p r = false →
      (F1.rel p q ↔ F2.rel p q) → (F1.rel q p ↔ F2.rel q p) →
      (F1.rel q r ↔ F2.rel q r) ∧ (F1.rel r q ↔ F2.rel r q) := by
    intro p q r hpq hqr hpr h1 h2
    -- In any TransOri F, `F p q → F r q` (else `F q r` would give `F p r`!) and `F q p → F q r`.
    have hdir : ∀ F : TransOri G, (F.rel p q ↔ F.rel r q) ∧ (F.rel q p ↔ F.rel q r) := by
      intro F
      have hpq_or := (F.covers p q).mp hpq
      have hqr_or := (F.covers q r).mp hqr
      have hpr_not : ¬ F.rel p r ∧ ¬ F.rel r p := by
        constructor <;> intro h
        · have := (F.covers p r).mpr (Or.inl h); rw [hpr] at this; cases this
        · have := (F.covers p r).mpr (Or.inr h); rw [hpr] at this; cases this
      refine ⟨⟨fun hpqF => ?_, fun hrqF => ?_⟩, ⟨fun hqpF => ?_, fun hqrF => ?_⟩⟩
      · rcases hqr_or with hqrF | hrqF
        · exact absurd (F.trans p q r hpqF hqrF) hpr_not.1
        · exact hrqF
      · rcases hpq_or with hpqF | hqpF
        · exact hpqF
        · exact absurd (F.trans r q p hrqF hqpF) hpr_not.2
      · rcases hqr_or with hqrF | hrqF
        · exact hqrF
        · exact absurd (F.trans r q p hrqF hqpF) hpr_not.2
      · rcases hpq_or with hpqF | hqpF
        · exact absurd (F.trans p q r hpqF hqrF) hpr_not.1
        · exact hqpF
    have d1 := hdir F1
    have d2 := hdir F2
    exact ⟨by rw [← d1.2, h2, d2.2], by rw [← d1.1, h1, d2.1]⟩
  rcases hs with ⟨he1, he2, hcases⟩
  have ha1 : F1.rel e1.1 e1.2 ↔ F2.rel e1.1 e1.2 := hag _ _ (Or.inl ⟨rfl, rfl⟩)
  have ha2 : F1.rel e1.2 e1.1 ↔ F2.rel e1.2 e1.1 := hag _ _ (Or.inr ⟨rfl, rfl⟩)
  have hgoal : (F1.rel e2.1 e2.2 ↔ F2.rel e2.1 e2.2) ∧ (F1.rel e2.2 e2.1 ↔ F2.rel e2.2 e2.1) := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨ha1, ha2⟩
    · rw [← h1, ← h2]; exact ⟨ha2, ha1⟩
    · rw [← h1] at he2 ⊢
      have := hp3 e1.2 e1.1 e2.2 (by rw [G.symm]; exact he1) he2 h2 ha2 ha1
      exact this
    · rw [← h1] at he2 ⊢
      have := hp3 e1.2 e1.1 e2.1 (by rw [G.symm]; exact he1) (by rw [G.symm]; exact he2) h2 ha2 ha1
      exact ⟨this.2, this.1⟩
    · rw [← h1] at he2 ⊢
      exact hp3 e1.1 e1.2 e2.2 he1 he2 h2 ha1 ha2
    · rw [← h1] at he2 ⊢
      have := hp3 e1.1 e1.2 e2.1 he1 (by rw [G.symm]; exact he2) h2 ha1 ha2
      exact ⟨this.2, this.1⟩
  intro u v huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hgoal.1
  · exact hgoal.2

/-- Gallai's Unique Transitive Orientation Theorem:
    Any two transitive orientations of a prime graph are either equal or exact reversals. -/
theorem gallai_prime_unique_trans_ori {n : Nat} {G : Graph n} (hp : IsPrime G)
    (F1 F2 : TransOri G) :
    (∀ x y, F1.rel x y ↔ F2.rel x y) ∨ (∀ x y, F1.rel x y ↔ F2.rel y x) := by
  by_cases hex : ∃ a b, G.adj a b = true
  · rcases hex with ⟨a, b, hab⟩
    let F2op : TransOri G := {
      rel := fun x y => F2.rel y x
      asymm := fun x y h1 h2 => F2.asymm y x h1 h2
      covers := fun x y => by rw [F2.covers x y]; exact Or.comm
      trans := fun x y z h1 h2 => F2.trans z y x h2 h1
    }
    -- Helper: if `F1` and `F` agree on `(a, b)`, they agree everywhere!
    have hall : ∀ (F : TransOri G), (F1.rel a b ↔ F.rel a b) → (F1.rel b a ↔ F.rel b a) →
        ∀ x y, F1.rel x y ↔ F.rel x y := by
      intro F h1 h2 x y
      by_cases hxy : G.adj x y = true
      · have hcl := gallai_prime_single_edge_class G hp hab hxy
        have hprop : ∀ e, SameEdgeClass G (a, b) e →
            ∀ u v, (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) → (F1.rel u v ↔ F.rel u v) := by
          intro e hce
          induction hce with
          | refl =>
            intro u v huv
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1
            · exact h2
          | step _ hs ih => exact transOri_step_preserves_agree F1 F hs ih
        exact hprop (x, y) hcl x y (Or.inl ⟨rfl, rfl⟩)
      · have hxyf : G.adj x y = false := by cases h : G.adj x y; rfl; exact absurd h hxy
        have h1n : ¬ F1.rel x y := fun h => by have := (F1.covers x y).mpr (Or.inl h); rw [hxyf] at this; cases this
        have h2n : ¬ F.rel x y := fun h => by have := (F.covers x y).mpr (Or.inl h); rw [hxyf] at this; cases this
        exact ⟨fun h => absurd h h1n, fun h => absurd h h2n⟩
    rcases (F1.covers a b).mp hab with h1ab | h1ba
    · rcases (F2.covers a b).mp hab with h2ab | h2ba
      · left; exact hall F2 ⟨fun _ => h2ab, fun _ => h1ab⟩
          ⟨fun h => absurd h (F1.asymm _ _ h1ab), fun h => absurd h (F2.asymm _ _ h2ab)⟩
      · right; exact hall F2op ⟨fun _ => h2ba, fun _ => h1ab⟩
          ⟨fun h => absurd h (F1.asymm _ _ h1ab), fun h => absurd h (F2.asymm _ _ h2ba)⟩
    · rcases (F2.covers a b).mp hab with h2ab | h2ba
      · right; exact hall F2op ⟨fun h => absurd h (F1.asymm _ _ h1ba), fun h => absurd h (F2.asymm _ _ h2ab)⟩
          ⟨fun _ => h2ab, fun _ => h1ba⟩
      · left; exact hall F2 ⟨fun h => absurd h (F1.asymm _ _ h1ba), fun h => absurd h (F2.asymm _ _ h2ba)⟩
          ⟨fun _ => h2ba, fun _ => h1ba⟩
  · left
    intro x y
    have hxyf : G.adj x y = false := by
      cases h : G.adj x y
      · rfl
      · exfalso; exact hex ⟨x, y, h⟩
    have h1n : ¬ F1.rel x y := fun h => by have := (F1.covers x y).mpr (Or.inl h); rw [hxyf] at this; cases this
    have h2n : ¬ F2.rel x y := fun h => by have := (F2.covers x y).mpr (Or.inl h); rw [hxyf] at this; cases this
    exact ⟨fun h => absurd h h1n, fun h => absurd h h2n⟩

/-- The inversion graph of a permutation `σ : Perm n` as a `Graph n`. -/
def invGraph {n : Nat} (σ : Perm n) : Graph n where
  adj i j := σ.invAdj i j
  irrefl i := by simp [Perm.invAdj]
  symm i j := by
    simp only [Perm.invAdj]
    by_cases h : (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j)
    · have h' : (j < i ∧ σ i < σ j) ∨ (i < j ∧ σ j < σ i) := Or.symm h
      simp [h, h']
    · have h' : ¬((j < i ∧ σ i < σ j) ∨ (i < j ∧ σ j < σ i)) := fun hc => h (Or.symm hc)
      simp [h, h']

/-- Unique realization of prime permutation graphs:
    If `invGraph π` is prime and `φ : Perm k` is a graph isomorphism from `invGraph π` to `invGraph ρ`,
    then `φ` equals one of `id`, `rev`, `π`, or `rev ∘ π`! -/
theorem prime_perm_four_symmetries {k : Nat} {π ρ φ : Perm k}
    (hp : IsPrime (invGraph π))
    (hφ : ∀ i j, π.invAdj i j = ρ.invAdj (φ i) (φ j)) :
    (∀ i, φ i = i) ∨
    (∀ i, φ i = Perm.rev k i) ∨
    (∀ i, φ i = π i) ∨
    (∀ i, φ i = Perm.rev k (π i)) := by
  let G := invGraph π
  -- Canonical transitive orientations of `G` and `G.compl` from `π`:
  let F1 : TransOri G := {
    rel := fun i j => i < j ∧ π j < π i
    asymm := fun _ _ h1 h2 => by omega
    covers := fun i j => by simp [G, invGraph, Perm.invAdj]
    trans := fun _ _ _ h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h2.2 h1.2⟩
  }
  let F1' : TransOri G := {
    rel := fun i j => φ i < φ j ∧ ρ (φ j) < ρ (φ i)
    asymm := fun _ _ h1 h2 => by omega
    covers := fun i j => by
      change π.invAdj i j = true ↔ _
      rw [hφ i j]
      simp [Perm.invAdj]
    trans := fun _ _ _ h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h2.2 h1.2⟩
  }
  let F2 : TransOri G.compl := {
    rel := fun i j => i < j ∧ π i < π j
    asymm := fun _ _ h1 h2 => by omega
    covers := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [compl]
      · rw [compl_adj_iff G hij]
        simp only [G, invGraph, Perm.invAdj, decide_eq_false_iff_not]
        have hne_val : (π i).val ≠ (π j).val := fun h => hij (π.injective (Fin.ext h))
        have hne_pos : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [Fin.lt_def]
        omega
    trans := fun _ _ _ h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h1.2 h2.2⟩
  }
  let F2' : TransOri G.compl := {
    rel := fun i j => φ i < φ j ∧ ρ (φ i) < ρ (φ j)
    asymm := fun _ _ h1 h2 => by omega
    covers := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [compl]
      · rw [compl_adj_iff G hij]
        change π.invAdj i j = false ↔ _
        rw [hφ i j]
        simp only [Perm.invAdj, decide_eq_false_iff_not]
        have hne_p : (φ i).val ≠ (φ j).val := fun h => hij (φ.injective (Fin.ext h))
        have hne_v : (ρ (φ i)).val ≠ (ρ (φ j)).val := fun h => hij (φ.injective (ρ.injective (Fin.ext h)))
        simp only [Fin.lt_def]
        omega
    trans := fun _ _ _ h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h1.2 h2.2⟩
  }
  have hmono_id : ∀ (ψ : Perm k), (∀ i j, i < j → ψ i < ψ j) → ∀ i, ψ i = i := by
    intro ψ hψ
    have hge : ∀ (m : Nat) (hm : m < k), m ≤ (ψ ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have hlt : ψ ⟨m, by omega⟩ < ψ ⟨m + 1, hm⟩ := hψ _ _ (by simp [Fin.lt_def])
        simp only [Fin.lt_def] at hlt
        omega
    have hsymm_mono : ∀ i j, i < j → ψ.symm i < ψ.symm j := by
      intro i j hij
      apply Classical.byContradiction
      intro hge'
      have hord : ψ.symm j < ψ.symm i ∨ ψ.symm j = ψ.symm i := by
        simp only [Fin.lt_def, Fin.ext_iff] at hge' ⊢; omega
      rcases hord with hlt | heq
      · have := hψ _ _ hlt; rw [Perm.apply_symm, Perm.apply_symm] at this; omega
      · have := congrArg ψ heq; rw [Perm.apply_symm, Perm.apply_symm] at this; subst this; omega
    have hge_symm : ∀ (m : Nat) (hm : m < k), m ≤ (ψ.symm ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have hlt : ψ.symm ⟨m, by omega⟩ < ψ.symm ⟨m + 1, hm⟩ := hsymm_mono _ _ (by simp [Fin.lt_def])
        simp only [Fin.lt_def] at hlt
        omega
    intro i
    apply Fin.ext
    have h1 : i.val ≤ (ψ i).val := hge i.val i.isLt
    have h2 : (ψ i).val ≤ (ψ.symm (ψ i)).val := hge_symm (ψ i).val (ψ i).isLt
    rw [Perm.symm_apply] at h2
    omega
  have h1 := gallai_prime_unique_trans_ori hp F1 F1'
  have h2 := gallai_prime_unique_trans_ori ((isPrime_compl G).mpr hp) F2 F2'
  rcases h1 with h1eq | h1op <;> rcases h2 with h2eq | h2op
  · -- `φ` preserves `<` on positions!
    left
    apply hmono_id φ
    intro i j hij
    have hne_v : (π i).val ≠ (π j).val := fun h => by
      have := congrArg Fin.val (π.injective (Fin.ext h)); simp only [Fin.lt_def] at hij; omega
    by_cases hv : π j < π i
    · exact ((h1eq i j).mp ⟨hij, hv⟩).1
    · have hv' : π i < π j := by simp only [Fin.lt_def] at hv ⊢; omega
      exact ((h2eq i j).mp ⟨hij, hv'⟩).1
  · -- `φ` reverses `<` on values: `π j < π i → φ i < φ j`, so `rev ∘ φ ∘ π⁻¹` is order-preserving!
    right; right; right
    have hrev_mono : ∀ a b : Fin k, a < b → Perm.rev k (φ (π.symm a)) < Perm.rev k (φ (π.symm b)) := by
      intro a b hab
      rw [Perm.rev_lt_iff]
      let i := π.symm b
      let j := π.symm a
      have hv : π j < π i := by simp [i, j, hab]
      have hne_p : i ≠ j := fun h => by
        have := congrArg π h; simp [i, j] at this; subst this; omega
      by_cases hp_lt : i < j
      · exact ((h1eq i j).mp ⟨hp_lt, hv⟩).1
      · have hp_gt : j < i := by
          have : i.val ≠ j.val := fun h => hne_p (Fin.ext h)
          simp only [Fin.lt_def] at hp_lt ⊢; omega
        exact ((h2op j i).mp ⟨hp_gt, hv⟩).1
    have hid := hmono_id (Perm.comp (Perm.rev k) (Perm.comp φ π.symm)) hrev_mono
    intro i
    have := hid (π i)
    simp only [Perm.comp, Perm.symm_apply] at this
    have h2 := congrArg (Perm.rev k) this
    simpa [Perm.rev_rev] using h2
  · -- `φ` preserves `<` on values: `π i < π j → φ i < φ j`, so `φ ∘ π⁻¹` is order-preserving!
    right; right; left
    have hval_mono : ∀ a b : Fin k, a < b → φ (π.symm a) < φ (π.symm b) := by
      intro a b hab
      let i := π.symm a
      let j := π.symm b
      have hv : π i < π j := by simp [i, j, hab]
      have hne_p : i ≠ j := fun h => by
        have := congrArg π h; simp [i, j] at this; subst this; omega
      by_cases hp_lt : i < j
      · exact ((h2eq i j).mp ⟨hp_lt, hv⟩).1
      · have hp_gt : j < i := by
          have : i.val ≠ j.val := fun h => hne_p (Fin.ext h)
          simp only [Fin.lt_def] at hp_lt ⊢; omega
        exact ((h1op j i).mp ⟨hp_gt, hv⟩).1
    have hid := hmono_id (Perm.comp φ π.symm) hval_mono
    intro i
    have := hid (π i)
    simpa [Perm.comp, Perm.symm_apply] using this
  · -- `φ` reverses `<` on positions: `i < j → φ j < φ i`, so `rev ∘ φ` is order-preserving!
    right; left
    have hrev_mono : ∀ i j : Fin k, i < j → Perm.rev k (φ i) < Perm.rev k (φ j) := by
      intro i j hij
      rw [Perm.rev_lt_iff]
      have hne_v : (π i).val ≠ (π j).val := fun h => by
        have := congrArg Fin.val (π.injective (Fin.ext h)); simp only [Fin.lt_def] at hij; omega
      by_cases hv : π j < π i
      · exact ((h1op i j).mp ⟨hij, hv⟩).1
      · have hv' : π i < π j := by simp only [Fin.lt_def] at hv ⊢; omega
        exact ((h2op i j).mp ⟨hij, hv'⟩).1
    have hid := hmono_id (Perm.comp (Perm.rev k) φ) hrev_mono
    intro i
    have := hid i
    simp only [Perm.comp] at this
    have h2 := congrArg (Perm.rev k) this
    simpa [Perm.rev_rev] using h2

end Graph

end MTV
