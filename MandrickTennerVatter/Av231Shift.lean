import MandrickTennerVatter.GallaiPrime

/-!
# Av231Shift: Exact Structure of Av(231, 4312), Layered Permutations, and Shift-Conjugacy Equivalence

We prove the core structural theorems for our proof of Mandrick–Tenner–Vatter Conjectures 8.3 & 8.5:
1. `av231_4312_shiftPlusEquiv`: Any `A, B ∈ Av(231, 4312)` with `G_A ≅ G_B` satisfy `ShiftPlusEquiv A B`.
2. `av312_3421_shiftMinusEquiv`: Mirror theorem for `Av(312, 3421)` via `revComp`.
3. `layered_graphIso_conjugate`: Any layered permutations `A, B ∈ Av(231, 312)` with `G_A ≅ G_B` are conjugate.
-/

namespace MTV

namespace Perm

/-! ### Helper Lemmas on `finCount`, Rank, and `nthOf` -/

theorem invAdj_symm {m : Nat} (A : Perm m) (u v : Fin m) :
    A.invAdj u v = A.invAdj v u :=
  (Graph.invGraph A).symm u v

theorem list_length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (X Y : List α), X.Nodup → (∀ z ∈ X, z ∈ Y) → X.length ≤ Y.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, Y, hnd, hs => by
    rw [List.nodup_cons] at hnd
    have haY : a ∈ Y := hs a (List.mem_cons_self ..)
    have h1 : (Y.erase a).length = Y.length - 1 := List.length_erase_of_mem haY
    have hpos : 0 < Y.length := List.length_pos_of_mem haY
    have hs' : ∀ z ∈ as, z ∈ Y.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by subst h; exact hz))).mpr
        (hs z (List.mem_cons_of_mem _ hz))
    have := list_length_le_of_nodup_subset as (Y.erase a) hnd.2 hs'
    simp only [List.length_cons]; omega

theorem countP_or_disjoint {α : Type} (L : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ L, ¬ (p x = true ∧ q x = true)) :
    L.countP (fun x => p x || q x) = L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hdisj_a := hdisj a (List.mem_cons_self ..)
    have hdisj_as : ∀ x ∈ as, ¬ (p x = true ∧ q x = true) :=
      fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have ih' := ih hdisj_as
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq, ih']
    · simp [hp, hq, ih']; omega
    · simp [hp, hq, ih']; omega
    · exact absurd ⟨hp, hq⟩ hdisj_a

theorem finCount_or_disjoint {m : Nat} (p q : Fin m → Bool)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    finCount (fun x => p x || q x) = finCount p + finCount q :=
  countP_or_disjoint (List.finRange m) p q (fun x _ => hdisj x)

theorem finCount_congr {m : Nat} (p q : Fin m → Bool) (h : ∀ x, p x = q x) :
    finCount p = finCount q := by
  have : p = q := funext h
  subst this; rfl

theorem finCount_eq_single {m : Nat} (a : Fin m) :
    finCount (fun x : Fin m => decide (x = a)) = 1 := by
  have h1 : ∀ {α : Type} [DecidableEq α] (L : List α) (x : α),
      L.Nodup → (L.countP (fun y => decide (y = x)) = if x ∈ L then 1 else 0) := by
    intro α _ L x hnd
    induction L with
    | nil => simp
    | cons b bs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      by_cases hbx : b = x
      · subst hbx
        have hnot : b ∉ bs := hnd.1
        simp [ih', hnot]
      · have hxb : x ≠ b := Ne.symm hbx
        simp [hbx, hxb, ih']
  have := h1 (List.finRange m) a (List.nodup_finRange m)
  simpa [finCount, List.mem_finRange] using this

theorem finCount_lt {m : Nat} (k : Nat) (hk : k ≤ m) :
    finCount (fun x : Fin m => decide (x.val < k)) = k := by
  induction k with
  | zero =>
    simp [finCount]
  | succ k ih =>
    have hsplit : ∀ x : Fin m,
        decide (x.val < k + 1) = (decide (x.val < k) || decide (x = ⟨k, by omega⟩)) := by
      intro x
      by_cases h1 : x.val < k
      · have h2 : x.val < k + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : x.val = k
        · have hx : x = ⟨k, by omega⟩ := Fin.ext h2
          simp [hx]
        · have h3 : ¬ x.val < k + 1 := by omega
          have hx : x ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
          simp [h1, h3, hx]
    rw [finCount_congr _ _ hsplit, finCount_or_disjoint]
    · rw [ih (by omega), finCount_eq_single]
    · intro x ⟨ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb
      have : x.val = k := congrArg Fin.val hb
      omega

/-- Rank (0-indexed position) of `x` among all elements of `Fin m` satisfying `P`. -/
def rankIn {m : Nat} (P : Fin m → Bool) (x : Fin m) : Nat :=
  finCount (fun y : Fin m => P y && decide (y < x))

theorem rankIn_lt_finCount {m : Nat} (P : Fin m → Bool) {x : Fin m} (hx : P x = true) :
    rankIn P x < finCount P := by
  let Q : Fin m → Bool := fun y => P y && decide (x ≤ y)
  have hcov : ∀ y, P y = ((P y && decide (y < x)) || Q y) := by
    intro y
    cases hPy : P y
    · simp [Q, hPy]
    · by_cases hyx : y < x
      · simp [Q, hPy, hyx]
      · have hxy : x ≤ y := by simp only [Fin.lt_def, Fin.le_def] at hyx ⊢; omega
        simp [Q, hPy, hyx, hxy]
  have hdisj : ∀ y, ¬ ((P y && decide (y < x)) = true ∧ Q y = true) := by
    intro y ⟨h1, h2⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    simp only [Fin.lt_def, Fin.le_def] at h1 h2; omega
  have hsum : finCount P = rankIn P x + finCount Q := by
    rw [finCount_congr _ _ hcov, finCount_or_disjoint _ _ hdisj]; rfl
  have hQpos : 0 < finCount Q := by
    have hxmem : x ∈ (List.finRange m).filter Q := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [Q, hx]⟩
    simp only [finCount, List.countP_eq_length_filter]
    exact List.length_pos_of_mem hxmem
  omega

theorem rankIn_strict_mono {m : Nat} (P : Fin m → Bool) {x y : Fin m}
    (hx : P x = true) (hxy : x < y) : rankIn P x < rankIn P y := by
  let Q : Fin m → Bool := fun z => P z && decide (x ≤ z ∧ z < y)
  have hcov : ∀ z, (P z && decide (z < y)) = ((P z && decide (z < x)) || Q z) := by
    intro z
    cases hPz : P z
    · simp [Q, hPz]
    · by_cases hzx : z < x
      · have hzy : z < y := Nat.lt_trans hzx hxy
        simp [Q, hPz, hzx, hzy]
      · by_cases hzy : z < y
        · have hxz : x ≤ z := by simp only [Fin.lt_def, Fin.le_def] at hzx ⊢; omega
          simp [Q, hPz, hzx, hzy, hxz]
        · simp [Q, hPz, hzx, hzy]
  have hdisj : ∀ z, ¬ ((P z && decide (z < x)) = true ∧ Q z = true) := by
    intro z ⟨h1, h2⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    simp only [Fin.lt_def, Fin.le_def] at h1 h2; omega
  have hsum : rankIn P y = rankIn P x + finCount Q := by
    unfold rankIn
    rw [finCount_congr _ _ hcov, finCount_or_disjoint _ _ hdisj]
  have hQpos : 0 < finCount Q := by
    have hxmem : x ∈ (List.finRange m).filter Q := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [Q, hx, hxy]⟩
    simp only [finCount, List.countP_eq_length_filter]
    exact List.length_pos_of_mem hxmem
  omega

/-- The `r`-th element of `Fin m` satisfying `P` (using `(List.finRange m).filter P`). -/
def nthOf {m : Nat} (P : Fin m → Bool) (r : Nat) (hr : r < finCount P) : Fin m :=
  ((List.finRange m).filter P)[r]'(by
    simpa [finCount, List.countP_eq_length_filter] using hr)

theorem nthOf_mem {m : Nat} (P : Fin m → Bool) (r : Nat) (hr : r < finCount P) :
    P (nthOf P r hr) = true := by
  have hmem : nthOf P r hr ∈ (List.finRange m).filter P := List.getElem_mem _
  exact (List.mem_filter.mp hmem).2

/-- `finRange m` is strictly increasing, hence any filtered sublist is strictly increasing! -/
theorem filter_finRange_sorted {m : Nat} (P : Fin m → Bool) :
    ∀ (i j : Nat) (hi : i < ((List.finRange m).filter P).length)
      (hj : j < ((List.finRange m).filter P).length),
      i < j → ((List.finRange m).filter P)[i]'hi < ((List.finRange m).filter P)[j]'hj := by
  -- Helper: `List.Pairwise (· < ·) (List.finRange m)`!
  have hpw_fr : List.Pairwise (· < ·) (List.finRange m) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange, Fin.lt_def]
    exact hij
  have hpw : List.Pairwise (· < ·) ((List.finRange m).filter P) := hpw_fr.filter P
  exact List.pairwise_iff_getElem.mp hpw

theorem rankIn_nthOf {m : Nat} (P : Fin m → Bool) (r : Nat) (hr : r < finCount P) :
    rankIn P (nthOf P r hr) = r := by
  let L := (List.finRange m).filter P
  have hrL : r < L.length := by simpa [L, finCount, List.countP_eq_length_filter] using hr
  let x := L[r]'hrL
  have hsort := filter_finRange_sorted P
  -- Every element `y` satisfies `P y && y < x` iff `y` appears in `L.take r`!
  have hiff : ∀ y : Fin m, (P y && decide (y < x)) = true ↔ y ∈ L.take r := by
    intro y
    constructor
    · intro hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      have hyL : y ∈ L := by rw [List.mem_filter]; exact ⟨List.mem_finRange y, hy.1⟩
      rcases List.getElem_of_mem hyL with ⟨i, hi, rfl⟩
      have hir : i < r := by
        apply Classical.byContradiction
        intro hge
        by_cases heq : i = r
        · subst heq; simp only [Fin.lt_def] at hy; omega
        · have hri : r < i := by omega
          have hlt := hsort r i hrL hi hri
          dsimp only [x, L] at hy
          simp only [Fin.lt_def] at hlt hy; omega
      have hget : (L.take r)[i]'(by simp [List.length_take]; omega) = L[i]'hi := List.getElem_take
      rw [← hget]
      exact List.getElem_mem _
    · intro hy
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      have hir : i < r := by simp [List.length_take] at hi; omega
      have hiL : i < L.length := by omega
      have hget : (L.take r)[i]'hi = L[i]'hiL := List.getElem_take
      rw [hget]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(List.mem_filter.mp (List.getElem_mem hiL)).2, hsort i r hiL hrL hir⟩
  -- Both `(finRange m).filter (P && < x)` and `L.take r` are `Nodup` with the exact same elements!
  let A := (List.finRange m).filter (fun y => P y && decide (y < x))
  let B := L.take r
  have hndA : A.Nodup := (List.nodup_finRange m).filter _
  have hndB : B.Nodup := ((List.nodup_finRange m).filter P).sublist (List.take_sublist r L)
  have hAB : A.length ≤ B.length := list_length_le_of_nodup_subset A B hndA (fun z hz => (hiff z).mp (List.mem_filter.mp hz).2)
  have hBA : B.length ≤ A.length := list_length_le_of_nodup_subset B A hndB (fun z hz =>
    List.mem_filter.mpr ⟨List.mem_finRange z, (hiff z).mpr hz⟩)
  have hBlen : B.length = r := by simp [B, List.length_take, Nat.min_eq_left (by omega : r ≤ L.length)]
  simp only [rankIn, finCount, List.countP_eq_length_filter]
  change A.length = r
  omega

theorem nthOf_rankIn {m : Nat} (P : Fin m → Bool) {x : Fin m} (hx : P x = true) :
    nthOf P (rankIn P x) (rankIn_lt_finCount P hx) = x := by
  let y := nthOf P (rankIn P x) (rankIn_lt_finCount P hx)
  have hy : P y = true := nthOf_mem P _ _
  have hr : rankIn P y = rankIn P x := rankIn_nthOf P _ _
  apply Classical.byContradiction
  intro hne
  have hord : y < x ∨ x < y := by
    have : y.val ≠ x.val := fun h => hne (Fin.ext h)
    simp only [Fin.lt_def]; omega
  rcases hord with hlt | hgt
  · have := rankIn_strict_mono P hy hlt; omega
  · have := rankIn_strict_mono P hx hgt; omega

/-! ### Shift-Equivalence Definitions -/

/-- `(+1)`-shifted functional-graph equivalence between permutations `A, B : Perm m`. -/
def ShiftPlusEquiv {m : Nat} (A B : Perm m) : Prop :=
  ∃ ψ : Perm m,
    (∀ (h0 : 0 < m), ψ ⟨0, h0⟩ = ⟨0, h0⟩) ∧
    (∀ x : Fin m, (A x).val + 1 = m ↔ (B (ψ x)).val + 1 = m) ∧
    (∀ (x : Fin m) (hx : (A x).val + 1 < m) (hbx : (B (ψ x)).val + 1 < m),
      ψ ⟨(A x).val + 1, hx⟩ = ⟨(B (ψ x)).val + 1, hbx⟩)

/-- `(-1)`-shifted functional-graph equivalence between permutations `A, B : Perm m`. -/
def ShiftMinusEquiv {m : Nat} (A B : Perm m) : Prop :=
  ∃ ψ : Perm m,
    (∀ (hm : 0 < m), ψ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩) ∧
    (∀ x : Fin m, (A x).val = 0 ↔ (B (ψ x)).val = 0) ∧
    (∀ (x : Fin m) (hx : 0 < (A x).val) (hbx : 0 < (B (ψ x)).val),
      ψ ⟨(A x).val - 1, by omega⟩ = ⟨(B (ψ x)).val - 1, by omega⟩)

theorem shiftMinusEquiv_of_shiftPlusEquiv_revComp {m : Nat} {A B : Perm m}
    (h : ShiftPlusEquiv A.revComp B.revComp) : ShiftMinusEquiv A B := by
  rcases h with ⟨ψ, h0, hexit, hstep⟩
  let ψ' : Perm m := Perm.comp (rev m) (Perm.comp ψ (rev m))
  have hA_rc : ∀ x : Fin m, A.revComp (rev m x) = rev m (A x) := fun x => by
    simp only [revComp_apply, rev_rev]
  have hB_rc : ∀ x : Fin m, B.revComp (ψ (rev m x)) = rev m (B (ψ' x)) := fun x => rfl
  refine ⟨ψ', ?_, ?_, ?_⟩
  · intro hm
    change rev m (ψ (rev m ⟨m - 1, by omega⟩)) = ⟨m - 1, by omega⟩
    have hr : rev m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by apply Fin.ext; simp [rev]
    rw [hr, h0 hm]
    apply Fin.ext; simp [rev]
  · intro x
    have he := hexit (rev m x)
    have h1 : (A x).val < m := (A x).isLt
    have h2 : (B (ψ' x)).val < m := (B (ψ' x)).isLt
    have hB2 : (B.revComp (ψ (rev m x))).val + 1 = m ↔ (B (ψ' x)).val = 0 := by
      rw [hB_rc x]; simp only [rev]; omega
    have hA2 : (A.revComp (rev m x)).val + 1 = m ↔ (A x).val = 0 := by
      rw [hA_rc x]; simp only [rev]; omega
    rw [← hA2, ← hB2]
    exact he
  · intro x hx hbx
    have hx' : (A.revComp (rev m x)).val + 1 < m := by
      rw [hA_rc x]; simp only [rev]; have := (A x).isLt; omega
    have hbx' : (B.revComp (ψ (rev m x))).val + 1 < m := by
      rw [hB_rc x]; simp only [rev]; have := (B (ψ' x)).isLt; omega
    have hs := hstep (rev m x) hx' hbx'
    have harg1 : rev m ⟨(A x).val - 1, by omega⟩ = ⟨(A.revComp (rev m x)).val + 1, hx'⟩ := by
      apply Fin.ext; dsimp only; rw [hA_rc x]; simp only [rev]; have := (A x).isLt; omega
    have harg2 : rev m ⟨(B (ψ' x)).val - 1, by omega⟩ = ⟨(B.revComp (ψ (rev m x))).val + 1, hbx'⟩ := by
      apply Fin.ext; dsimp only; rw [hB_rc x]; simp only [rev]; have := (B (ψ' x)).isLt; omega
    change rev m (ψ (rev m ⟨(A x).val - 1, by omega⟩)) = ⟨(B (ψ' x)).val - 1, by omega⟩
    rw [harg1, hs, ← harg2, rev_rev]

/-! ### Left-to-Right Maxima & Connected Components of `Av(231)` -/

def isApex {m : Nat} (A : Perm m) (p : Fin m) : Prop :=
  ∀ i : Fin m, i < p → A i < A p

def isApexBool {m : Nat} (A : Perm m) (p : Fin m) : Bool :=
  (List.finRange m).all (fun i => decide (i < p → A i < A p))

theorem isApexBool_iff {m : Nat} (A : Perm m) (p : Fin m) :
    isApexBool A p = true ↔ isApex A p := by
  simp only [isApexBool, List.all_eq_true, decide_eq_true_eq, isApex]
  exact ⟨fun h i hi => h i (List.mem_finRange i) hi, fun h i _ hi => h i hi⟩

theorem apex_split {m : Nat} {A : Perm m} (h231 : Avoids231 A)
    {p : Fin m} (hp : isApex A p) {i j : Fin m} (hi : i < p) (hj : p ≤ j) :
    A i < A j := by
  by_cases hjp : j = p
  · subst hjp; exact hp i hi
  · have hpj : p < j := by simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at hj hjp ⊢; omega
    apply Classical.byContradiction
    intro hge
    have hji : A j < A i := by
      have hne : (A j).val ≠ (A i).val := fun h => by
        have := congrArg Fin.val (A.injective (Fin.ext h)); simp only [Fin.lt_def] at hi hpj; omega
      simp only [Fin.lt_def] at hge ⊢; omega
    exact h231 ⟨i, p, j, hi, hpj, hji, hp i hi⟩

theorem apex_preserves_prefix {m : Nat} {A : Perm m} (h231 : Avoids231 A)
    {p : Fin m} (hp : isApex A p) (x : Fin m) :
    x < p ↔ A x < p := by
  have hno_cross : ∀ i j : Fin m, i < p → p ≤ j → A i < A j := fun i j hi hj => apex_split h231 hp hi hj
  have hcount_eq : finCount (fun y : Fin m => decide (A y < p)) = finCount (fun y : Fin m => decide (y < p)) :=
    finCount_eq_of_bij _ _ A A.symm
      (fun y hy => ⟨hy, symm_apply A y⟩)
      (fun y hy => ⟨by simpa [apply_symm] using hy, apply_symm A y⟩)
  constructor
  · intro hxp
    apply Classical.byContradiction
    intro hAx
    let L1 := (List.finRange m).filter (fun y => decide (A y < p))
    let L2 := (List.finRange m).filter (fun y => decide (y < p))
    have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hxp]⟩
    have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
      intro y hy
      rw [List.mem_filter] at hy
      have hAy : A y < p := by simpa using hy.2
      have hyp : y < p := by
        apply Classical.byContradiction
        intro hge
        have hpy : p ≤ y := by simp only [Fin.lt_def, Fin.le_def] at hge ⊢; omega
        have := hno_cross x y hxp hpy
        simp only [Fin.lt_def] at hAx hAy this; omega
      have hyx : y ≠ x := fun h => by subst h; exact hAx hAy
      rw [List.mem_erase_of_ne hyx, List.mem_filter]
      exact ⟨List.mem_finRange y, by simp [hyp]⟩
    have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange m).filter _) hsub
    have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
    have h3 : 0 < L2.length := List.length_pos_of_mem hx2
    simp only [finCount, List.countP_eq_length_filter] at hcount_eq
    change L1.length = L2.length at hcount_eq
    omega
  · intro hAx
    apply Classical.byContradiction
    intro hge
    have hpx : p ≤ x := by simp only [Fin.lt_def, Fin.le_def] at hge ⊢; omega
    let L1 := (List.finRange m).filter (fun y => decide (y < p))
    let L2 := (List.finRange m).filter (fun y => decide (A y < p))
    have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hAx]⟩
    have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
      intro y hy
      rw [List.mem_filter] at hy
      have hyp : y < p := by simpa using hy.2
      have hyx : y ≠ x := fun h => by subst h; simp only [Fin.lt_def, Fin.le_def] at hyp hpx; omega
      have hAy : A y < p := Nat.lt_trans (hno_cross y x hyp hpx) hAx
      rw [List.mem_erase_of_ne hyx, List.mem_filter]
      exact ⟨List.mem_finRange y, by simp [hAy]⟩
    have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange m).filter _) hsub
    have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
    have h3 : 0 < L2.length := List.length_pos_of_mem hx2
    simp only [finCount, List.countP_eq_length_filter] at hcount_eq
    change L2.length = L1.length at hcount_eq
    omega

theorem apex_component {m : Nat} {A : Perm m} (h231 : Avoids231 A)
    {p : Fin m} (hp : isApex A p) :
    p ≤ A p ∧
    (∀ x : Fin m, p < x → x ≤ A p → p ≤ A x ∧ A x < A p) ∧
    (∀ (hq : (A p).val + 1 < m), isApex A ⟨(A p).val + 1, hq⟩) := by
  have hp_le_Ap : p ≤ A p := by
    apply Classical.byContradiction
    intro hlt
    have h1 : A p < p := by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega
    have h2 : p < p := (apex_preserves_prefix h231 hp p).mpr h1
    simp only [Fin.lt_def] at h2; omega
  have hmono_above : ∀ y z : Fin m, p < y → y < z → A p < A y → A p < A z := by
    intro y z hpy hyz hAy
    apply Classical.byContradiction
    intro hge
    have hAz : A z < A p := by
      have hne : (A z).val ≠ (A p).val := fun h => by
        have := congrArg Fin.val (A.injective (Fin.ext h)); simp only [Fin.lt_def] at hpy hyz; omega
      simp only [Fin.lt_def] at hge ⊢; omega
    exact h231 ⟨p, y, z, hpy, hyz, hAz, hAy⟩
  have hdown : ∀ x y : Fin m, x < y → A y ≤ A p → A x ≤ A p := by
    intro x y hxy hAy
    by_cases hxp : x < p
    · have := hp x hxp; simp only [Fin.lt_def, Fin.le_def] at this ⊢; omega
    · by_cases hxeq : x = p
      · subst hxeq; exact Nat.le_refl _
      · have hpx : p < x := by simp only [Fin.lt_def, Fin.ext_iff] at hxp hxeq ⊢; omega
        apply Classical.byContradiction
        intro hgt
        have hAx : A p < A x := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
        have := hmono_above x y hpx hxy hAx
        simp only [Fin.lt_def, Fin.le_def] at this hAy; omega
  have hiff : ∀ x : Fin m, x ≤ A p ↔ A x ≤ A p := by
    have hcount_eq : finCount (fun y : Fin m => decide (A y ≤ A p)) =
                     finCount (fun y : Fin m => decide (y ≤ A p)) :=
      finCount_eq_of_bij _ _ A A.symm
        (fun y hy => ⟨hy, symm_apply A y⟩)
        (fun y hy => ⟨by simpa [apply_symm] using hy, apply_symm A y⟩)
    intro x
    constructor
    · intro hxle
      apply Classical.byContradiction
      intro hAx
      let L1 := (List.finRange m).filter (fun y => decide (A y ≤ A p))
      let L2 := (List.finRange m).filter (fun y => decide (y ≤ A p))
      have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hxle]⟩
      have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
        intro y hy
        rw [List.mem_filter] at hy
        have hAy : A y ≤ A p := by simpa using hy.2
        have hyx_lt : y < x := by
          apply Classical.byContradiction
          intro hge
          by_cases heq : y = x
          · subst heq; exact hAx hAy
          · have hxy : x < y := by simp only [Fin.lt_def, Fin.ext_iff] at hge heq ⊢; omega
            exact hAx (hdown x y hxy hAy)
        have hyne : y ≠ x := fun h => by subst h; simp only [Fin.lt_def] at hyx_lt; omega
        rw [List.mem_erase_of_ne hyne, List.mem_filter]
        exact ⟨List.mem_finRange y, by simp [Fin.le_def]; simp only [Fin.lt_def, Fin.le_def] at hyx_lt hxle; omega⟩
      have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange m).filter _) hsub
      have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
      have h3 : 0 < L2.length := List.length_pos_of_mem hx2
      simp only [finCount, List.countP_eq_length_filter] at hcount_eq
      change L1.length = L2.length at hcount_eq
      omega
    · intro hAx
      apply Classical.byContradiction
      intro hxgt
      let L1 := (List.finRange m).filter (fun y => decide (y ≤ A p))
      let L2 := (List.finRange m).filter (fun y => decide (A y ≤ A p))
      have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hAx]⟩
      have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
        intro y hy
        rw [List.mem_filter] at hy
        have hyle : y ≤ A p := by simpa using hy.2
        have hyx : y < x := by simp only [Fin.lt_def, Fin.le_def] at hxgt hyle ⊢; omega
        have hyne : y ≠ x := fun h => by subst h; simp only [Fin.lt_def] at hyx; omega
        rw [List.mem_erase_of_ne hyne, List.mem_filter]
        exact ⟨List.mem_finRange y, by simp [hdown y x hyx hAx]⟩
      have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange m).filter _) hsub
      have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
      have h3 : 0 < L2.length := List.length_pos_of_mem hx2
      simp only [finCount, List.countP_eq_length_filter] at hcount_eq
      change L2.length = L1.length at hcount_eq
      omega
  refine ⟨hp_le_Ap, ?_, ?_⟩
  · intro x hpx hxle
    have hAx_le : A x ≤ A p := (hiff x).mp hxle
    have hAx_ne : A x ≠ A p := fun h => by
      have := A.injective h; subst this; simp only [Fin.lt_def] at hpx; omega
    have hAx_lt : A x < A p := by simp only [Fin.lt_def, Fin.le_def] at hAx_le hAx_ne ⊢; omega
    have hAx_ge : p ≤ A x := by
      apply Classical.byContradiction
      intro hlt
      have h1 : A x < p := by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega
      have h2 : x < p := (apex_preserves_prefix h231 hp x).mpr h1
      simp only [Fin.lt_def] at hpx h2; omega
    exact ⟨hAx_ge, hAx_lt⟩
  · intro hq i hi
    have hile : i ≤ A p := by simp only [Fin.lt_def, Fin.le_def] at hi ⊢; omega
    have hAi : A i ≤ A p := (hiff i).mp hile
    have hAq : A p < A ⟨(A p).val + 1, hq⟩ := by
      apply Classical.byContradiction
      intro hle
      have h1 : A ⟨(A p).val + 1, hq⟩ ≤ A p := by simp only [Fin.lt_def, Fin.le_def] at hle ⊢; omega
      have h2 : (⟨(A p).val + 1, hq⟩ : Fin m) ≤ A p := (hiff _).mpr h1
      simp only [Fin.le_def] at h2; omega
    simp only [Fin.lt_def, Fin.le_def] at hAi hAq ⊢; omega

def compApexLoop {m : Nat} (A : Perm m) (hm : 0 < m) : Nat → Fin m
  | 0 => ⟨0, hm⟩
  | k + 1 =>
    if hk : k + 1 < m then
      if isApexBool A ⟨k + 1, hk⟩ then ⟨k + 1, hk⟩ else compApexLoop A hm k
    else compApexLoop A hm k

def compApex {m : Nat} (A : Perm m) (x : Fin m) : Fin m :=
  compApexLoop A (by have := x.isLt; omega) x.val

theorem compApex_spec {m : Nat} {A : Perm m} (h231 : Avoids231 A) (x : Fin m) :
    isApex A (compApex A x) ∧ compApex A x ≤ x ∧ x ≤ A (compApex A x) := by
  have hm : 0 < m := by have := x.isLt; omega
  have h0_apex : isApex A ⟨0, hm⟩ := fun i hi => by simp only [Fin.lt_def] at hi; omega
  have hloop : ∀ k, k < m →
      let p := compApexLoop A hm k
      isApex A p ∧ p.val ≤ k ∧ ∀ q : Fin m, p.val < q.val → q.val ≤ k → ¬ isApex A q := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h0_apex, Nat.le_refl 0, fun q hq1 hq2 => by omega⟩
    | succ k ih =>
      intro hk
      unfold compApexLoop
      simp only [hk, ↓reduceDIte]
      by_cases ha : isApexBool A ⟨k + 1, hk⟩ = true
      · simp only [ha, ↓reduceIte]
        exact ⟨(isApexBool_iff A _).mp ha, Nat.le_refl _, fun q hq1 hq2 => by
          have : (⟨k + 1, hk⟩ : Fin m).val = k + 1 := rfl; omega⟩
      · have haf : isApexBool A ⟨k + 1, hk⟩ = false := by
          cases h : isApexBool A ⟨k + 1, hk⟩; rfl; exact absurd h ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2, h3⟩ := ih (by omega)
        refine ⟨h1, by omega, fun q hq1 hq2 => ?_⟩
        by_cases hqk : q.val = k + 1
        · have hqeq : q = ⟨k + 1, hk⟩ := Fin.ext hqk
          rw [hqeq, ← isApexBool_iff]; simp [haf]
        · exact h3 q hq1 (by omega)
  have ⟨h1, h2, h3⟩ := hloop x.val x.isLt
  have h1' : isApex A (compApex A x) := h1
  have h2' : compApex A x ≤ x := h2
  have h3' : ∀ q : Fin m, (compApex A x).val < q.val → q.val ≤ x.val → ¬ isApex A q := h3
  refine ⟨h1', h2', ?_⟩
  apply Classical.byContradiction
  intro hgt
  have hq_lt : (A (compApex A x)).val + 1 < m := by
    have := x.isLt; simp only [Fin.le_def] at hgt; omega
  have hq_apex := (apex_component h231 h1').2.2 hq_lt
  have hp_le_Ap := (apex_component h231 h1').1
  exact h3' ⟨(A (compApex A x)).val + 1, hq_lt⟩
    (by simp only [Fin.le_def] at hp_le_Ap; dsimp only; omega)
    (by simp only [Fin.le_def] at hgt; dsimp only; omega)
    hq_apex

theorem compApex_of_isApex {m : Nat} {A : Perm m} (h231 : Avoids231 A) {p : Fin m} (hp : isApex A p) :
    compApex A p = p := by
  have hs := compApex_spec h231 p
  apply Fin.ext
  apply Classical.byContradiction
  intro hne
  have hlt : compApex A p < p := by
    have := hs.2.1; simp only [Fin.lt_def, Fin.le_def] at this ⊢; omega
  have h1 := (apex_component h231 hs.1).2.1 p hlt hs.2.2
  have h2 := hp (compApex A p) hlt
  simp only [Fin.lt_def] at h1 h2; omega

theorem reach_iff_compApex_eq {m : Nat} {A : Perm m} (h231 : Avoids231 A) (x y : Fin m) :
    (Graph.invGraph A).Reach x y ↔ compApex A x = compApex A y := by
  have hadj_same : ∀ u v : Fin m, A.invAdj u v = true → compApex A u = compApex A v := by
    intro u v huv
    have hlt_no_edge : ∀ a b : Fin m, compApex A a < compApex A b → A.invAdj a b = false := by
      intro a b hlt
      have ha := compApex_spec h231 a
      have hb := compApex_spec h231 b
      have ha_lt_pb : a < compApex A b := by
        apply Classical.byContradiction
        intro hge
        have hpb_le_a : compApex A b ≤ a := by simp only [Fin.lt_def, Fin.le_def] at hge ⊢; omega
        have hpb_le_Apa : compApex A b ≤ A (compApex A a) := Nat.le_trans hpb_le_a ha.2.2
        have hApb_lt := (apex_component h231 ha.1).2.1 (compApex A b) hlt hpb_le_Apa
        have hApa_lt := hb.1 (compApex A a) hlt
        simp only [Fin.lt_def] at hApb_lt hApa_lt; omega
      have hab_pos : a < b := by
        have := hb.2.1; simp only [Fin.lt_def, Fin.le_def] at ha_lt_pb this ⊢; omega
      have hab_val : A a < A b := apex_split h231 hb.1 ha_lt_pb hb.2.1
      simp only [invAdj, decide_eq_false_iff_not]
      simp only [Fin.lt_def] at hab_pos hab_val ⊢
      omega
    apply Classical.byContradiction
    intro hne
    have hord : compApex A u < compApex A v ∨ compApex A v < compApex A u := by
      have : (compApex A u).val ≠ (compApex A v).val := fun h => hne (Fin.ext h)
      simp only [Fin.lt_def]; omega
    rcases hord with hlt | hgt
    · rw [hlt_no_edge u v hlt] at huv; cases huv
    · have hvu : A.invAdj v u = true := by rw [invAdj_symm]; exact huv
      rw [hlt_no_edge v u hgt] at hvu; cases hvu
  constructor
  · intro hr
    induction hr with
    | refl => rfl
    | step _ hadj ih => exact ih.trans (hadj_same _ _ hadj)
  · intro heq
    have hto_apex : ∀ z : Fin m, (Graph.invGraph A).Reach (compApex A z) z := by
      intro z
      have hz := compApex_spec h231 z
      by_cases hzeq : z = compApex A z
      · rw [← hzeq]; exact Graph.Reach.refl z
      · have hlt : compApex A z < z := by
          have : z.val ≠ (compApex A z).val := fun h => hzeq (Fin.ext h)
          have := hz.2.1; simp only [Fin.lt_def, Fin.le_def] at this ⊢; omega
        have hval := (apex_component h231 hz.1).2.1 z hlt hz.2.2
        apply Graph.Reach.step (Graph.Reach.refl _)
        simp [Graph.invGraph, invAdj, hlt, hval.2]
    exact Graph.reach_trans (Graph.reach_symm (hto_apex x)) (heq ▸ hto_apex y)

/-! ### Interior Cliques of `Av(231, 4312)` and Exact Reversal Formula -/

theorem interior_invAdj_trans {m : Nat} {A : Perm m} (h231 : Avoids231 A) (h4312 : Avoids4312 A)
    {p x y z : Fin m} (hp : isApex A p)
    (hx : p < x ∧ x ≤ A p) (hy : p < y ∧ y ≤ A p) (hz : p < z ∧ z ≤ A p)
    (hxy : A.invAdj x y = true) (hyz : A.invAdj y z = true) (hxz_ne : x ≠ z) :
    A.invAdj x z = true := by
  have hno312 : ∀ a b c : Fin m, p < a → a < b → b < c → c ≤ A p →
      ¬ (A b < A c ∧ A c < A a) := by
    intro a b c hpa hab hbc hcp ⟨h1, h2⟩
    have hAa := (apex_component h231 hp).2.1 a hpa (by
      simp only [Fin.lt_def, Fin.le_def] at hab hbc hcp ⊢; omega)
    exact h4312 ⟨p, a, b, c, hpa, hab, hbc, h1, h2, hAa.2⟩
  simp only [invAdj, decide_eq_true_eq] at hxy hyz ⊢
  simp only [Fin.lt_def] at hxy hyz ⊢
  have hne : x.val ≠ z.val := fun h => hxz_ne (Fin.ext h)
  have hne_v : (A x).val ≠ (A z).val := fun h => hxz_ne (A.injective (Fin.ext h))
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; exact ⟨by omega, by omega⟩
  · by_cases hxz : x.val < z.val
    · left; refine ⟨hxz, ?_⟩
      apply Classical.byContradiction
      intro hge
      exact h231 ⟨x, z, y, hxz, h3, h2, by simp only [Fin.lt_def]; omega⟩
    · right; refine ⟨by omega, ?_⟩
      apply Classical.byContradiction
      intro hge
      exact h231 ⟨z, x, y, by simp only [Fin.lt_def]; omega, h1, h4, by simp only [Fin.lt_def]; omega⟩
  · by_cases hxz : x.val < z.val
    · left; refine ⟨hxz, ?_⟩
      apply Classical.byContradiction
      intro hge
      exact hno312 y x z hy.1 h1 hxz hz.2 ⟨by simp only [Fin.lt_def]; omega, h4⟩
    · right; refine ⟨by omega, ?_⟩
      apply Classical.byContradiction
      intro hge
      exact hno312 y z x hy.1 h3 (by simp only [Fin.lt_def]; omega) hx.2 ⟨by simp only [Fin.lt_def]; omega, h2⟩
  · right; exact ⟨by omega, by omega⟩

/-- The interior clique of a non-apex vertex `x` in `A ∈ Av(231, 4312)` (as a Bool predicate). -/
def intClique {m : Nat} (A : Perm m) (x : Fin m) (y : Fin m) : Bool :=
  decide (compApex A y = compApex A x) && !(isApexBool A y) &&
  (decide (y = x) || A.invAdj x y)

theorem intClique_iff {m : Nat} {A : Perm m} (h231 : Avoids231 A) {x y : Fin m}
    (_hx : ¬ isApex A x) :
    intClique A x y = true ↔
      (compApex A x < y ∧ y ≤ A (compApex A x) ∧ (y = x ∨ A.invAdj x y = true)) := by
  have hsx := compApex_spec h231 x
  have hsy := compApex_spec h231 y
  simp only [intClique, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hce, hnay⟩, hyx⟩
    have hnay' : ¬ isApex A y := fun ha => by rw [(isApexBool_iff A y).mpr ha] at hnay; cases hnay
    have hne : y ≠ compApex A x := fun h => hnay' (h ▸ hsx.1)
    have hlt : compApex A x < y := by
      have h1 : compApex A x ≤ y := hce ▸ hsy.2.1
      have h2 : y.val ≠ (compApex A x).val := fun h => hne (Fin.ext h)
      simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
    exact ⟨hlt, hce ▸ hsy.2.2, hyx⟩
  · rintro ⟨hlt, hle, hyx⟩
    have hce : compApex A y = compApex A x := by
      apply (reach_iff_compApex_eq h231 y x).mp
      have hpy : (Graph.invGraph A).Reach (compApex A x) y := by
        have hval := (apex_component h231 hsx.1).2.1 y hlt hle
        apply Graph.Reach.step (Graph.Reach.refl _)
        simp [Graph.invGraph, invAdj, hlt, hval.2]
      have hpx : (Graph.invGraph A).Reach (compApex A x) x :=
        (reach_iff_compApex_eq h231 (compApex A x) x).mpr (compApex_of_isApex h231 hsx.1)
      exact Graph.reach_trans (Graph.reach_symm hpy) hpx
    have hnay : isApexBool A y = false := by
      cases h : isApexBool A y
      · rfl
      · exfalso
        have hay := (isApexBool_iff A y).mp h
        have := compApex_of_isApex h231 hay
        rw [this] at hce
        rw [hce] at hlt; simp only [Fin.lt_def] at hlt; omega
    exact ⟨⟨hce, hnay⟩, hyx⟩

theorem intClique_symm_trans {m : Nat} {A : Perm m} (h231 : Avoids231 A) (h4312 : Avoids4312 A)
    {x y : Fin m} (hx : ¬ isApex A x) (hy : intClique A x y = true) :
    ¬ isApex A y ∧ intClique A x = intClique A y := by
  have hy_spec := (intClique_iff h231 hx).mp hy
  have hsx := compApex_spec h231 x
  have hnay : ¬ isApex A y := fun ha => by
    have hce : compApex A y = y := compApex_of_isApex h231 ha
    have hce2 : compApex A y = compApex A x := by
      simp only [intClique, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.1.1
    rw [hce] at hce2; rw [hce2] at hy_spec; simp only [Fin.lt_def] at hy_spec; omega
  have hce : compApex A y = compApex A x := by
    simp only [intClique, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.1.1
  have hx_lt : compApex A x < x := by
    have hne : x ≠ compApex A x := fun h => hx (h ▸ hsx.1)
    have h1 := hsx.2.1; have h2 : x.val ≠ (compApex A x).val := fun h => hne (Fin.ext h)
    simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
  refine ⟨hnay, funext fun z => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [intClique_iff h231 hx, intClique_iff h231 hnay, hce]
  constructor
  · rintro ⟨hz1, hz2, hzx⟩
    refine ⟨hz1, hz2, ?_⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · right
      rcases hy_spec.2.2 with rfl | hxy
      · exact hzx.resolve_left hzy
      · rcases hzx with rfl | hxz
        · rw [invAdj_symm]; exact hxy
        · exact interior_invAdj_trans h231 h4312 hsx.1 ⟨hy_spec.1, hy_spec.2.1⟩ ⟨hx_lt, hsx.2.2⟩
            ⟨hz1, hz2⟩ (by rw [invAdj_symm]; exact hxy) hxz (Ne.symm hzy)
  · rintro ⟨hz1, hz2, hzy⟩
    refine ⟨hz1, hz2, ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      rcases hy_spec.2.2 with rfl | hxy
      · exact hzy.resolve_left hzx
      · rcases hzy with rfl | hyz
        · exact hxy
        · exact interior_invAdj_trans h231 h4312 hsx.1 ⟨hx_lt, hsx.2.2⟩ ⟨hy_spec.1, hy_spec.2.1⟩
            ⟨hz1, hz2⟩ hxy hyz (Ne.symm hzx)

theorem interior_clique_order {m : Nat} {A : Perm m} (h231 : Avoids231 A) (h4312 : Avoids4312 A)
    {x : Fin m} (hx : ¬ isApex A x) :
    let p := compApex A x
    (∀ y z : Fin m, intClique A x y = true → p < z → z ≤ A p → intClique A x z = false →
      (y < z ↔ A y < A z)) ∧
    (∀ y z : Fin m, intClique A x y = true → intClique A x z = true →
      (y < z ↔ A z < A y)) ∧
    (∀ a b c : Fin m, intClique A x a = true → intClique A x c = true →
      a < b → b < c → intClique A x b = true) := by
  intro p
  have hsx := compApex_spec h231 x
  have h1 : ∀ y z : Fin m, intClique A x y = true → p < z → z ≤ A p → intClique A x z = false →
      (y < z ↔ A y < A z) := by
    intro y z hy hzp hzm hnz
    have hys := intClique_symm_trans h231 h4312 hx hy
    have hno_edge : A.invAdj y z = false := by
      cases h : A.invAdj y z
      · rfl
      · exfalso
        have hce_y : compApex A y = p := by
          simp only [intClique, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.1.1
        have hz_in : intClique A y z = true := by
          rw [intClique_iff h231 hys.1, hce_y]
          exact ⟨hzp, hzm, Or.inr h⟩
        rw [← hys.2] at hz_in; rw [hz_in] at hnz; cases hnz
    have hyz_ne : y ≠ z := fun h => by subst h; rw [hy] at hnz; cases hnz
    simp only [invAdj, decide_eq_false_iff_not] at hno_edge
    have hne_p : y.val ≠ z.val := fun h => hyz_ne (Fin.ext h)
    have hne_v : (A y).val ≠ (A z).val := fun h => hyz_ne (A.injective (Fin.ext h))
    simp only [Fin.lt_def] at hno_edge ⊢; omega
  have h2 : ∀ y z : Fin m, intClique A x y = true → intClique A x z = true →
      (y < z ↔ A z < A y) := by
    intro y z hy hz
    by_cases heq : y = z
    · subst heq; simp only [Fin.lt_def]; omega
    · have hys := intClique_symm_trans h231 h4312 hx hy
      rw [hys.2] at hz
      have hzs := (intClique_iff h231 hys.1).mp hz
      have hadj : A.invAdj y z = true := hzs.2.2.resolve_left (Ne.symm heq)
      simp only [invAdj, decide_eq_true_eq] at hadj
      simp only [Fin.lt_def] at hadj ⊢; omega
  have h3 : ∀ a b c : Fin m, intClique A x a = true → intClique A x c = true →
      a < b → b < c → intClique A x b = true := by
    intro a b c ha hc hab hbc
    have has := (intClique_iff h231 hx).mp ha
    have hcs := (intClique_iff h231 hx).mp hc
    have hbp : p < b := Nat.lt_trans has.1 hab
    have hbm : b ≤ A p := by
      have h1 : c ≤ A p := hcs.2.1
      simp only [Fin.lt_def, Fin.le_def] at hbc h1 ⊢; omega
    cases hb : intClique A x b
    · exfalso
      have h1ab : A a < A b := (h1 a b ha hbp hbm hb).mp hab
      have h1bc : A b < A c := by
        have hcb_n : ¬ c < b := by simp only [Fin.lt_def] at hbc ⊢; omega
        have hne_v : (A b).val ≠ (A c).val := fun h => by
          have := congrArg Fin.val (A.injective (Fin.ext h)); simp only [Fin.lt_def] at hbc; omega
        have : ¬ A c < A b := fun h => hcb_n ((h1 c b hc hbp hbm hb).mpr h)
        simp only [Fin.lt_def] at this ⊢; omega
      have hac : A c < A a := (h2 a c ha hc).mp (Nat.lt_trans hab hbc)
      simp only [Fin.lt_def] at h1ab h1bc hac; omega
    · rfl
  exact ⟨h1, h2, h3⟩

/-- THE EXACT REVERSAL LEMMA FOR INTERIOR CLIQUES OF `Av(231, 4312)`:
    For any non-apex `x`, `(A x).val + 1 < m`, `y := ⟨(A x).val + 1, _⟩` lies in `intClique A x`,
    and `rankIn (intClique A x) y + rankIn (intClique A x) x + 1 = finCount (intClique A x)`!! -/
theorem interior_shift_reverses_rank {m : Nat} {A : Perm m} (h231 : Avoids231 A) (h4312 : Avoids4312 A)
    {x : Fin m} (hx : ¬ isApex A x) :
    ∃ (hxlt : (A x).val + 1 < m),
      intClique A x ⟨(A x).val + 1, hxlt⟩ = true ∧
      rankIn (intClique A x) ⟨(A x).val + 1, hxlt⟩ + rankIn (intClique A x) x + 1 =
      finCount (intClique A x) := by
  let p := compApex A x
  let C := intClique A x
  have hsx : isApex A p ∧ p ≤ x ∧ x ≤ A p := compApex_spec h231 x
  have hcomp := apex_component h231 hsx.1
  have hord := interior_clique_order h231 h4312 hx
  have hx_lt_p : p < x := by
    have hne : x ≠ p := fun h => hx (h ▸ hsx.1)
    have h1 := hsx.2.1; have h2 : x.val ≠ p.val := fun h => hne (Fin.ext h)
    simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
  have hx_inC : C x = true := by
    rw [show C x = intClique A x x from rfl, intClique_iff h231 hx]
    exact ⟨hx_lt_p, hsx.2.2, Or.inl rfl⟩
  have hAx_bounds : p ≤ A x ∧ A x < A p := hcomp.2.1 x hx_lt_p hsx.2.2
  have hxlt : (A x).val + 1 < m := by
    have := (A p).isLt; simp only [Fin.lt_def] at hAx_bounds; omega
  -- Step 1: Compute `(A x).val` by characterizing `A z < A x`!
  have hAz_iff : ∀ z : Fin m, decide (A z < A x) =
      ((decide (z < p) || (decide (p < z ∧ z < x) && !C z)) || (C z && decide (x < z))) := by
    intro z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hzp : z < p
    · have hAz_lt : A z < A x := by
        have h1 : A z < p := (apex_preserves_prefix h231 hsx.1 z).mp hzp
        simp only [Fin.lt_def, Fin.le_def] at h1 hAx_bounds ⊢; omega
      exact ⟨fun _ => Or.inl (Or.inl hzp), fun _ => hAz_lt⟩
    · by_cases hzeq : z = p
      · subst hzeq
        have h1 : ¬ A p < A x := by simp only [Fin.lt_def] at hAx_bounds ⊢; omega
        have h2 : ¬ p < p := by simp only [Fin.lt_def]; omega
        have hCp : C p = false := by
          cases h : C p; rfl
          exfalso; have := (intClique_iff h231 hx).mp h; simp only [Fin.lt_def] at this; omega
        simp [h1, h2, hCp]
      · have hpz : p < z := by
          have : z.val ≠ p.val := fun h => hzeq (Fin.ext h)
          simp only [Fin.lt_def] at hzp ⊢; omega
        by_cases hzm : z ≤ A p
        · cases hCz : C z
          · -- `z ∈ (p, A p]` and `z ∉ C`: `A z < A x ↔ z < x`!
            have hiff : z < x ↔ A z < A x := by
              have hne : z ≠ x := fun h => by subst h; rw [hx_inC] at hCz; cases hCz
              have h1 := hord.1 x z hx_inC hpz hzm hCz
              have hne_p : z.val ≠ x.val := fun h => hne (Fin.ext h)
              have hne_v : (A z).val ≠ (A x).val := fun h => hne (A.injective (Fin.ext h))
              simp only [Fin.lt_def] at h1 ⊢; omega
            constructor
            · intro hAz; left; right; exact ⟨⟨hpz, hiff.mpr hAz⟩, rfl⟩
            · rintro ((h | ⟨⟨_, hzx⟩, _⟩) | ⟨hc, _⟩)
              · exact absurd h hzp
              · exact hiff.mp hzx
              · cases hc
          · -- `z ∈ C`: `A z < A x ↔ x < z`!
            have hiff : x < z ↔ A z < A x := hord.2.1 x z hx_inC hCz
            constructor
            · intro hAz; right; exact ⟨rfl, hiff.mpr hAz⟩
            · rintro ((h | ⟨_, hcf⟩) | ⟨_, hxz⟩)
              · exact absurd h hzp
              · cases hcf
              · exact hiff.mp hxz
        · -- `z > A p`: then `A z > A p > A x` (because `q = A p + 1 ≤ z` is an apex)!
          have hq_lt : (A p).val + 1 < m := by have := z.isLt; simp only [Fin.le_def] at hzm; omega
          let q : Fin m := ⟨(A p).val + 1, hq_lt⟩
          have hq_ap : isApex A q := hcomp.2.2 hq_lt
          have hqz : q ≤ z := by simp only [Fin.le_def, q] at hzm ⊢; omega
          have hAz_ge : q ≤ A z := by
            apply Classical.byContradiction
            intro hlt
            have h1 : A z < q := by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega
            have h2 : z < q := (apex_preserves_prefix h231 hq_ap z).mpr h1
            simp only [Fin.lt_def, Fin.le_def] at h2 hqz; omega
          have hAz_not : ¬ A z < A x := by
            simp only [Fin.lt_def, Fin.le_def, q] at hAz_ge hAx_bounds ⊢; omega
          have hzx_not : ¬ z < x := by
            have := hsx.2.2; simp only [Fin.lt_def, Fin.le_def] at hzm this ⊢; omega
          have hCz : C z = false := by
            cases h : C z; rfl
            exfalso; exact hzm ((intClique_iff h231 hx).mp h).2.1
          simp [hAz_not, hzp, hzx_not, hCz]
  -- Step 2: Compute `x.val` by decomposing `z < x` into the same pieces!
  have hzx_iff : ∀ z : Fin m, decide (z < x) =
      (((decide (z < p) || decide (z = p)) || (decide (p < z ∧ z < x) && !C z)) ||
       (C z && decide (z < x))) := by
    intro z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hzp : z < p
    · have hzx : z < x := Nat.lt_trans hzp hx_lt_p
      exact ⟨fun _ => Or.inl (Or.inl (Or.inl hzp)), fun _ => hzx⟩
    · by_cases hzeq : z = p
      · subst hzeq; exact ⟨fun _ => Or.inl (Or.inl (Or.inr rfl)), fun _ => hx_lt_p⟩
      · have hpz : p < z := by
          have : z.val ≠ p.val := fun h => hzeq (Fin.ext h)
          simp only [Fin.lt_def] at hzp ⊢; omega
        cases hCz : C z
        · constructor
          · intro hzx; left; right; exact ⟨⟨hpz, hzx⟩, rfl⟩
          · rintro (((h | h) | ⟨⟨_, hzx⟩, _⟩) | ⟨hc, _⟩)
            · exact absurd h hzp
            · exact absurd h hzeq
            · exact hzx
            · cases hc
        · constructor
          · intro hzx; right; exact ⟨rfl, hzx⟩
          · rintro (((h | h) | ⟨_, hc⟩) | ⟨_, hzx⟩)
            · exact absurd h hzp
            · exact absurd h hzeq
            · cases hc
            · exact hzx
  -- Evaluate both `finCount`s!
  have hAx_val : (A x).val = finCount (fun z => decide (A z < A x)) := by
    have h1 := finCount_eq_of_bij (fun z => decide (A z < A x)) (fun z => decide (z < A x)) A A.symm
      (fun z hz => ⟨hz, symm_apply A z⟩)
      (fun z hz => ⟨by simpa [apply_symm] using hz, apply_symm A z⟩)
    rw [h1]
    simpa [Fin.lt_def] using (finCount_lt (A x).val (by omega)).symm
  have hx_val : x.val = finCount (fun z => decide (z < x)) := by
    simpa [Fin.lt_def] using (finCount_lt x.val (by omega)).symm
  have hcnt_A : (A x).val =
      finCount (fun z => decide (z < p)) +
      finCount (fun z => decide (p < z ∧ z < x) && !C z) +
      finCount (fun z => C z && decide (x < z)) := by
    rw [hAx_val, finCount_congr _ _ hAz_iff, finCount_or_disjoint, finCount_or_disjoint]
    · intro z ⟨h1, h2⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [Fin.lt_def] at h1 h2; omega
    · intro z ⟨h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
      rcases h1 with hzp | ⟨⟨_, hzx⟩, hnc⟩
      · have hzs := (intClique_iff h231 hx).mp h2.1
        simp only [Fin.lt_def] at hzp hzs; omega
      · rw [h2.1] at hnc; cases hnc
  have hcnt_x : x.val =
      finCount (fun z => decide (z < p)) + 1 +
      finCount (fun z => decide (p < z ∧ z < x) && !C z) +
      finCount (fun z => C z && decide (z < x)) := by
    rw [hx_val, finCount_congr _ _ hzx_iff, finCount_or_disjoint, finCount_or_disjoint, finCount_or_disjoint, finCount_eq_single]
    · intro z ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; subst h2; simp only [Fin.lt_def] at h1; omega
    · intro z ⟨h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rcases h1 with hzp | rfl
      · simp only [Fin.lt_def] at hzp h2; omega
      · simp only [Fin.lt_def] at h2; omega
    · intro z ⟨h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
      rcases h1 with (hzp | rfl) | ⟨_, hnc⟩
      · have hzs := (intClique_iff h231 hx).mp h2.1; simp only [Fin.lt_def] at hzp hzs; omega
      · have hzs := (intClique_iff h231 hx).mp h2.1; simp only [Fin.lt_def] at hzs; omega
      · rw [h2.1] at hnc; cases hnc
  -- Step 3: Let `c_lt = rankIn C x`, `c_gt = finCount (C && x < z)`, so `|C| = c_lt + 1 + c_gt`!
  let c_lt := finCount (fun z => C z && decide (z < x))
  let c_gt := finCount (fun z => C z && decide (x < z))
  have hC_sz : finCount C = c_lt + 1 + c_gt := by
    have hsplit : ∀ z, C z = (((C z && decide (z < x)) || decide (z = x)) || (C z && decide (x < z))) := by
      intro z
      cases hCz : C z
      · by_cases hzx : z = x
        · subst hzx; rw [hx_inC] at hCz; cases hCz
        · simp [hzx]
      · by_cases hzx : z < x
        · simp [hzx]
        · by_cases hzeq : z = x
          · subst hzeq; simp
          · have hxz : x < z := by
              have : z.val ≠ x.val := fun h => hzeq (Fin.ext h)
              simp only [Fin.lt_def] at hzx ⊢; omega
            simp [hzx, hzeq, hxz]
    rw [finCount_congr _ _ hsplit, finCount_or_disjoint, finCount_or_disjoint, finCount_eq_single]
    · intro z ⟨h1, h2⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; subst h2; simp only [Fin.lt_def] at h1; omega
    · intro z ⟨h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rcases h1 with ⟨_, hzx⟩ | rfl <;> (simp only [Fin.lt_def] at h2 ⊢; omega)
  -- Notice from `hcnt_A` and `hcnt_x`: `(A x).val + 1 + c_lt = x.val + c_gt`!
  have hshift_eq : (A x).val + 1 + c_lt = x.val + c_gt := by omega
  -- Because `C` is a contiguous interval (`hord.2.2`), EVERY element of `C` has value in `[x - c_lt, x + c_gt]`,
  -- AND EVERY `z` in `[x - c_lt, x + c_gt]` lies in `C`!!
  -- Even simpler: let `a_min := nthOf C 0 _` and `a_max := nthOf C (finCount C - 1) _`!
  have hC_pos : 0 < finCount C := by omega
  let a_min := nthOf C 0 hC_pos
  let a_max := nthOf C (finCount C - 1) (by omega)
  have hmin_in : C a_min = true := nthOf_mem C 0 hC_pos
  have hmax_in : C a_max = true := nthOf_mem C (finCount C - 1) (by omega)
  -- For ANY `r < finCount C`, `(nthOf C r _).val = a_min.val + r` (because `C` is contiguous)!
  have hcontig : ∀ (r : Nat) (hr : r < finCount C), (nthOf C r hr).val = a_min.val + r := by
    intro r
    induction r with
    | zero => intro hr; simp [a_min]
    | succ r ih =>
      intro hr
      have hr' : r < finCount C := by omega
      have hprev := ih hr'
      have hlt : nthOf C r hr' < nthOf C (r + 1) hr :=
        filter_finRange_sorted C r (r + 1)
          (by simpa [finCount, List.countP_eq_length_filter] using hr')
          (by simpa [finCount, List.countP_eq_length_filter] using hr)
          (by omega)
      have hge : a_min.val + (r + 1) ≤ (nthOf C (r + 1) hr).val := by
        simp only [Fin.lt_def] at hlt; omega
      -- If strictly greater, then `b = ⟨a_min.val + r + 1, _⟩` lies strictly between `nthOf C r` and `nthOf C (r+1)`,
      -- so `b ∈ C` (by `hord.2.2`), giving `r < rankIn C b < r + 1`, IMPOSSIBLE!
      apply Classical.byContradiction
      intro hne
      have hgt : a_min.val + r + 1 < (nthOf C (r + 1) hr).val := by omega
      let b : Fin m := ⟨a_min.val + r + 1, by have := (nthOf C (r + 1) hr).isLt; omega⟩
      have hb_in : C b = true := hord.2.2 (nthOf C r hr') b (nthOf C (r + 1) hr)
        (nthOf_mem C r hr') (nthOf_mem C (r + 1) hr)
        (by simp only [Fin.lt_def, b]; omega)
        (by simp only [Fin.lt_def, b]; omega)
      have hr1 : rankIn C (nthOf C r hr') < rankIn C b :=
        rankIn_strict_mono C (nthOf_mem C r hr') (by simp only [Fin.lt_def, b]; omega)
      have hr2 : rankIn C b < rankIn C (nthOf C (r + 1) hr) :=
        rankIn_strict_mono C hb_in (by simp only [Fin.lt_def, b]; omega)
      rw [rankIn_nthOf C r hr'] at hr1
      rw [rankIn_nthOf C (r + 1) hr] at hr2
      omega
  -- Apply `hcontig` to `x` (which has rank `c_lt`) and to `r_y := c_gt`!
  have hx_eq : nthOf C c_lt (by omega) = x := nthOf_rankIn C hx_inC
  have hx_val_eq : x.val = a_min.val + c_lt := by
    have := hcontig c_lt (by omega)
    rw [hx_eq] at this; exact this
  have htarget_eq : nthOf C c_gt (by omega) = ⟨(A x).val + 1, hxlt⟩ := by
    apply Fin.ext
    rw [hcontig c_gt (by omega)]
    dsimp only
    omega
  refine ⟨hxlt, ?_, ?_⟩
  · rw [← htarget_eq]; exact nthOf_mem C c_gt (by omega)
  · rw [← htarget_eq, rankIn_nthOf C c_gt (by omega)]
    change c_gt + c_lt + 1 = finCount C
    omega

/-! ### Main Theorem of `Av231Shift`: `ShiftPlusEquiv` for `Av(231, 4312)` -/

/-- Step 1: Any graph isomorphism `φ : invGraph A ≅ invGraph B` (`A, B ∈ Av(231, 4312)`) can be
    adjusted inside complete-graph components so that it maps apices bijectively to apices! -/
theorem exists_apex_preserving_iso {m : Nat} {A B : Perm m}
    (hA231 : Avoids231 A) (_hA4312 : Avoids4312 A)
    (hB231 : Avoids231 B) (hB4312 : Avoids4312 B)
    (hiso : GraphIso A B) :
    ∃ φ : Perm m,
      (∀ i j, A.invAdj i j = B.invAdj (φ i) (φ j)) ∧
      (∀ x, isApex A x ↔ isApex B (φ x)) := by
  rcases hiso with ⟨φ, hφ⟩
  -- Key property: `φ` maps connected components of `invGraph A` to connected components of `invGraph B`!
  have hreach_φ : ∀ x y, (Graph.invGraph A).Reach x y ↔ (Graph.invGraph B).Reach (φ x) (φ y) := by
    intro x y
    constructor
    · intro hr
      induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih =>
        apply Graph.Reach.step ih
        change B.invAdj _ _ = true
        rw [← hφ]; exact hadj
    · intro hr
      have hback : ∀ u v, (Graph.invGraph B).Reach u v → (Graph.invGraph A).Reach (φ.symm u) (φ.symm v) := by
        intro u v h
        induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih =>
          apply Graph.Reach.step ih
          change A.invAdj _ _ = true
          rw [hφ, apply_symm, apply_symm]; exact hadj
      have := hback (φ x) (φ y) hr
      simpa [symm_apply] using this
  have hcomp_φ : ∀ x y, compApex A x = compApex A y ↔ compApex B (φ x) = compApex B (φ y) := by
    intro x y
    rw [← reach_iff_compApex_eq hA231, ← reach_iff_compApex_eq hB231, hreach_φ]
  -- Helper: if `y` is a universal vertex in its component of `invGraph B`, and `y ≠ compApex B y`,
  -- then that ENTIRE component of `invGraph B` is a CLIQUE!
  have huniv_clique : ∀ (q y : Fin m), isApex B q → compApex B y = q → y ≠ q →
      (∀ z : Fin m, compApex B z = q → z ≠ y → B.invAdj y z = true) →
      ∀ u v : Fin m, compApex B u = q → compApex B v = q → u ≠ v → B.invAdj u v = true := by
    intro q y hq hcy hyne huniv u v hcu hcv huv
    by_cases huq : u = q
    · subst huq
      have hv_spec := compApex_spec hB231 v
      rw [hcv] at hv_spec
      have hlt : u < v := by
        have : u.val ≠ v.val := fun h => huv (Fin.ext h)
        simp only [Fin.lt_def, Fin.le_def] at hv_spec ⊢; omega
      have hval := (apex_component hB231 hq).2.1 v hlt hv_spec.2.2
      simp [invAdj, hlt, hval.2]
    · by_cases hvq : v = q
      · subst hvq
        have hu_spec := compApex_spec hB231 u
        rw [hcu] at hu_spec
        have hlt : v < u := by
          have : v.val ≠ u.val := fun h => huq (Fin.ext h.symm)
          simp only [Fin.lt_def, Fin.le_def] at hu_spec ⊢; omega
        have hval := (apex_component hB231 hq).2.1 u hlt hu_spec.2.2
        simp [invAdj, hlt, hval.2]
      · -- Both `u, v ∈ (q, B q]`! And `y ∈ (q, B q]` is adjacent to BOTH `u` and `v` (unless equal)!
        by_cases huy : u = y
        · subst huy; exact huniv v hcv (Ne.symm huv)
        · by_cases hvy : v = y
          · subst hvy; rw [invAdj_symm]; exact huniv u hcu huy
          · have hu_s := compApex_spec hB231 u; rw [hcu] at hu_s
            have hv_s := compApex_spec hB231 v; rw [hcv] at hv_s
            have hy_s := compApex_spec hB231 y; rw [hcy] at hy_s
            have hu_lt : q < u := by
              have : u.val ≠ q.val := fun h => huq (Fin.ext h)
              simp only [Fin.lt_def, Fin.le_def] at hu_s ⊢; omega
            have hv_lt : q < v := by
              have : v.val ≠ q.val := fun h => hvq (Fin.ext h)
              simp only [Fin.lt_def, Fin.le_def] at hv_s ⊢; omega
            have hy_lt : q < y := by
              have : y.val ≠ q.val := fun h => hyne (Fin.ext h)
              simp only [Fin.lt_def, Fin.le_def] at hy_s ⊢; omega
            exact interior_invAdj_trans hB231 hB4312 hq ⟨hu_lt, hu_s.2.2⟩ ⟨hy_lt, hy_s.2.2⟩
              ⟨hv_lt, hv_s.2.2⟩ (by rw [invAdj_symm]; exact huniv u hcu huy)
              (huniv v hcv hvy) huv
  -- For any `x`, `φ (compApex A x)` is universal in `compApex B (φ x)`'s component of `B`!
  have hφp_univ : ∀ (x z : Fin m), compApex B z = compApex B (φ x) → z ≠ φ (compApex A x) →
      B.invAdj (φ (compApex A x)) z = true := by
    intro x z hcz hzne
    let u := φ.symm z
    have hcu : compApex A u = compApex A x := by
      rw [hcomp_φ u x, apply_symm]; exact hcz
    have hup : u ≠ compApex A x := fun h => hzne (by rw [← h, apply_symm])
    have hus := compApex_spec hA231 u
    rw [hcu] at hus
    have hlt : compApex A x < u := by
      have : u.val ≠ (compApex A x).val := fun h => hup (Fin.ext h)
      simp only [Fin.lt_def, Fin.le_def] at hus ⊢; omega
    have hval := (apex_component hA231 hus.1).2.1 u hlt hus.2.2
    have hadj : A.invAdj (compApex A x) u = true := by simp [invAdj, hlt, hval.2]
    rw [hφ, apply_symm] at hadj
    exact hadj
  -- Define the involution `sw : Fin m → Fin m` on `B`'s vertices:
  -- Inside each component `q` of `B`, let `a_q := φ (compApex A (φ.symm q))`.
  -- `sw` swaps `q` and `a_q` (and fixes all other vertices of the component)!
  let aOf : Fin m → Fin m := fun v => φ (compApex A (φ.symm (compApex B v)))
  have haOf_comp : ∀ v, compApex B (aOf v) = compApex B v := by
    intro v
    change compApex B (φ (compApex A (φ.symm (compApex B v)))) = compApex B v
    have h1 : compApex A (compApex A (φ.symm (compApex B v))) = compApex A (φ.symm (compApex B v)) :=
      compApex_of_isApex hA231 (compApex_spec hA231 _).1
    have h2 := (hcomp_φ (compApex A (φ.symm (compApex B v))) (φ.symm (compApex B v))).mp h1
    rw [apply_symm] at h2
    exact h2.trans (compApex_of_isApex hB231 (compApex_spec hB231 v).1)
  have haOf_const : ∀ u v, compApex B u = compApex B v → aOf u = aOf v := by
    intro u v h; simp only [aOf, h]
  let swFun : Fin m → Fin m := fun v =>
    let q := compApex B v
    let a := aOf v
    if v = q then a else if v = a then q else v
  have hsw_comp : ∀ v, compApex B (swFun v) = compApex B v := by
    intro v
    dsimp only [swFun]
    split
    · exact haOf_comp v
    · split
      · exact compApex_of_isApex hB231 (compApex_spec hB231 v).1
      · rfl
  have hsw_invol : ∀ v, swFun (swFun v) = v := by
    intro v
    dsimp only [swFun]
    split
    · rename_i hvq
      have hq1 : compApex B (aOf v) = compApex B v := haOf_comp v
      have ha1 : aOf (aOf v) = aOf v := haOf_const _ _ hq1
      rw [hq1, ha1]
      split
      · rename_i h2; exact h2.trans hvq.symm
      · split
        · exact hvq.symm
        · rename_i _ h3; exact absurd rfl h3
    · rename_i hvq
      split
      · rename_i hva
        have hq1 : compApex B (compApex B v) = compApex B v := compApex_of_isApex hB231 (compApex_spec hB231 v).1
        have ha1 : aOf (compApex B v) = aOf v := haOf_const _ _ hq1
        rw [hq1, ha1]
        split
        · exact hva.symm
        · rename_i h2; exact absurd rfl h2
      · rename_i hva
        rfl
  -- Show `swFun` is a graph automorphism of `invGraph B`!
  have hsw_aut : ∀ u v, B.invAdj u v = B.invAdj (swFun u) (swFun v) := by
    intro u v
    by_cases hsame : compApex B u = compApex B v
    · -- Same component `q`! If `aOf u = compApex B u`, `swFun` is the identity on `u` and `v`!
      by_cases haeq : aOf u = compApex B u
      · have hau : swFun u = u := by
          dsimp only [swFun]; rw [haeq]
          split
          · rename_i h; exact h.symm
          · rfl
        have hav : swFun v = v := by
          dsimp only [swFun]; rw [haOf_const v u hsame.symm, haeq, ← hsame]
          split
          · rename_i h; exact h.symm
          · rfl
        rw [hau, hav]
      · -- Otherwise `aOf u ≠ compApex B u` is universal in component `q`, so the ENTIRE component is a clique!
        have hcl := huniv_clique (compApex B u) (aOf u) (compApex_spec hB231 u).1 (haOf_comp u) haeq
          (fun z hcz hzne => by
            have := hφp_univ (φ.symm (compApex B u)) z
              (by rw [apply_symm, compApex_of_isApex hB231 (compApex_spec hB231 u).1]; exact hcz) hzne
            exact this)
        by_cases huv : u = v
        · subst huv
          have h1 : B.invAdj u u = false := (Graph.invGraph B).irrefl u
          have h2 : B.invAdj (swFun u) (swFun u) = false := (Graph.invGraph B).irrefl (swFun u)
          exact h1.trans h2.symm
        · have hsw_ne : swFun u ≠ swFun v := fun h => huv (by have := congrArg swFun h; simpa [hsw_invol] using this)
          have h1 : B.invAdj u v = true := hcl u v rfl hsame.symm huv
          have h2 : B.invAdj (swFun u) (swFun v) = true :=
            hcl (swFun u) (swFun v) (hsw_comp u) ((hsw_comp v).trans hsame.symm) hsw_ne
          rw [h1, h2]
    · -- Different components: NO edges between distinct components in `B`!
      have h1 : B.invAdj u v = false := by
        cases h : B.invAdj u v
        · rfl
        · exfalso; exact hsame ((reach_iff_compApex_eq hB231 u v).mp (Graph.Reach.step (Graph.Reach.refl u) h))
      have h2 : B.invAdj (swFun u) (swFun v) = false := by
        cases h : B.invAdj (swFun u) (swFun v)
        · rfl
        · exfalso
          have := (reach_iff_compApex_eq hB231 (swFun u) (swFun v)).mp (Graph.Reach.step (Graph.Reach.refl _) h)
          rw [hsw_comp u, hsw_comp v] at this
          exact hsame this
      rw [h1, h2]
  let sw : Perm m := ⟨swFun, swFun, hsw_invol, hsw_invol⟩
  let φ1 : Perm m := Perm.comp sw φ
  refine ⟨φ1, fun i j => by simp only [φ1, Perm.comp]; rw [hφ i j, hsw_aut], ?_⟩
  intro x
  have hφ1_apex : ∀ p, isApex A p → φ1 p = compApex B (φ p) := by
    intro p hp
    change swFun (φ p) = compApex B (φ p)
    have hap : aOf (φ p) = φ p := by
      dsimp only [aOf]
      have hsame_c : compApex A (φ.symm (compApex B (φ p))) = compApex A p := by
        rw [hcomp_φ, apply_symm, compApex_of_isApex hB231 (compApex_spec hB231 (φ p)).1]
      rw [hsame_c, compApex_of_isApex hA231 hp]
    dsimp only [swFun]
    rw [hap]
    split
    · rename_i h; exact h
    · split
      · rfl
      · rename_i _ h2; exact absurd rfl h2
  constructor
  · intro hp
    rw [hφ1_apex x hp]
    exact (compApex_spec hB231 (φ x)).1
  · intro hbp
    -- `φ1 (compApex A x) = compApex B (φ (compApex A x)) = compApex B (φ x) = compApex B (φ1 x) = φ1 x`!
    have h1 : φ1 (compApex A x) = compApex B (φ (compApex A x)) :=
      hφ1_apex (compApex A x) (compApex_spec hA231 x).1
    have h2 : compApex B (φ (compApex A x)) = compApex B (φ x) :=
      (hcomp_φ (compApex A x) x).mp (compApex_of_isApex hA231 (compApex_spec hA231 x).1)
    have h3 : compApex B (φ1 x) = compApex B (φ x) := hsw_comp (φ x)
    have h4 : compApex B (φ1 x) = φ1 x := compApex_of_isApex hB231 hbp
    have h5 : φ1 (compApex A x) = φ1 x := by rw [h1, h2, ← h3, h4]
    have h6 : compApex A x = x := φ1.injective h5
    rw [← h6]
    exact (compApex_spec hA231 x).1

/-- MAIN THEOREM OF `Av231Shift`:
    For any `A, B ∈ Av(231, 4312)` with isomorphic inversion graphs `G_A ≅ G_B`,
    `ShiftPlusEquiv A B` holds! -/
theorem av231_4312_shiftPlusEquiv {m : Nat} {A B : Perm m}
    (hA231 : Avoids231 A) (hA4312 : Avoids4312 A)
    (hB231 : Avoids231 B) (hB4312 : Avoids4312 B)
    (hiso : GraphIso A B) : ShiftPlusEquiv A B := by
  rcases exists_apex_preserving_iso hA231 hA4312 hB231 hB4312 hiso with ⟨φ, hφ, hφ_ap⟩
  have hφ_ap_bool : ∀ x, isApexBool A x = isApexBool B (φ x) := by
    intro x; apply Bool.eq_iff_iff.mpr; rw [isApexBool_iff, isApexBool_iff]; exact hφ_ap x
  have hφ_symm_ap : ∀ y, isApex B y ↔ isApex A (φ.symm y) := by
    intro y; have := hφ_ap (φ.symm y); rw [apply_symm] at this; exact this.symm
  -- Equal number of apices!
  have hap_cnt : finCount (isApexBool A) = finCount (isApexBool B) :=
    finCount_eq_of_bij _ _ φ φ.symm
      (fun x hx => ⟨by rw [← hφ_ap_bool]; exact hx, symm_apply φ x⟩)
      (fun y hy => ⟨by rw [hφ_ap_bool, apply_symm]; exact hy, apply_symm φ y⟩)
  -- `φ` maps `intClique A x` bijectively onto `intClique B (φ x)` for every non-apex `x`!
  have hcomp_φ : ∀ u v, compApex A u = compApex A v ↔ compApex B (φ u) = compApex B (φ v) := by
    intro u v
    rw [← reach_iff_compApex_eq hA231, ← reach_iff_compApex_eq hB231]
    constructor
    · intro hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih => exact Graph.Reach.step ih (by change B.invAdj _ _ = true; rw [← hφ]; exact hadj)
    · intro hr
      have hback : ∀ a b, (Graph.invGraph B).Reach a b → (Graph.invGraph A).Reach (φ.symm a) (φ.symm b) := by
        intro a b h; induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih => exact Graph.Reach.step ih (by change A.invAdj _ _ = true; rw [hφ, apply_symm, apply_symm]; exact hadj)
      simpa [symm_apply] using hback (φ u) (φ v) hr
  have hcl_φ : ∀ x y, intClique A x y = intClique B (φ x) (φ y) := by
    intro x y
    simp only [intClique]
    have h1 : decide (compApex A y = compApex A x) = decide (compApex B (φ y) = compApex B (φ x)) := by
      apply Bool.eq_iff_iff.mpr; simp [hcomp_φ]
    have h2 : isApexBool A y = isApexBool B (φ y) := hφ_ap_bool y
    have h3 : decide (y = x) = decide (φ y = φ x) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => h ▸ rfl, fun h => φ.injective h⟩
    have h4 : A.invAdj x y = B.invAdj (φ x) (φ y) := hφ x y
    rw [h1, h2, h3, h4]
  have hcl_cnt : ∀ x, finCount (intClique A x) = finCount (intClique B (φ x)) := fun x =>
    finCount_eq_of_bij _ _ φ φ.symm
      (fun y hy => ⟨by rw [← hcl_φ]; exact hy, symm_apply φ y⟩)
      (fun z hz => ⟨by rw [hcl_φ, apply_symm]; exact hz, apply_symm φ z⟩)
  -- Define `ψFun : Fin m → Fin m` and its inverse `ψInv : Fin m → Fin m`!
  let ψFun : Fin m → Fin m := fun x =>
    if hx : isApexBool A x = true then
      nthOf (isApexBool B) (rankIn (isApexBool A) x) (by rw [← hap_cnt]; exact rankIn_lt_finCount _ hx)
    else
      have hnx : ¬ isApex A x := fun h => hx ((isApexBool_iff A x).mpr h)
      have hxin : intClique A x x = true := by
        have hsx := compApex_spec hA231 x
        have hlt : compApex A x < x := by
          have hne : x ≠ compApex A x := fun h => hnx (h ▸ hsx.1)
          have h1 := hsx.2.1; have h2 : x.val ≠ (compApex A x).val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
        rw [intClique_iff hA231 hnx]; exact ⟨hlt, hsx.2.2, Or.inl rfl⟩
      nthOf (intClique B (φ x)) (rankIn (intClique A x) x)
        (by rw [← hcl_cnt x]; exact rankIn_lt_finCount _ hxin)
  let ψInv : Fin m → Fin m := fun y =>
    if hy : isApexBool B y = true then
      nthOf (isApexBool A) (rankIn (isApexBool B) y) (by rw [hap_cnt]; exact rankIn_lt_finCount _ hy)
    else
      have hny : ¬ isApex B y := fun h => hy ((isApexBool_iff B y).mpr h)
      have hyin : intClique B y y = true := by
        have hsy := compApex_spec hB231 y
        have hlt : compApex B y < y := by
          have hne : y ≠ compApex B y := fun h => hny (h ▸ hsy.1)
          have h1 := hsy.2.1; have h2 : y.val ≠ (compApex B y).val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
        rw [intClique_iff hB231 hny]; exact ⟨hlt, hsy.2.2, Or.inl rfl⟩
      have hcnt_inv : finCount (intClique A (φ.symm y)) = finCount (intClique B y) := by
        simpa [apply_symm] using hcl_cnt (φ.symm y)
      nthOf (intClique A (φ.symm y)) (rankIn (intClique B y) y)
        (by rw [hcnt_inv]; exact rankIn_lt_finCount _ hyin)
  -- Helper: for non-apex `x`, `ψFun x` is non-apex, lies in `intClique B (φ x)`, and `intClique A (φ.symm (ψFun x)) = intClique A x`!
  have hψ_nonapex : ∀ x (hx : isApexBool A x = false),
      let y := ψFun x
      isApexBool B y = false ∧ intClique B (φ x) y = true ∧
      intClique B y = intClique B (φ x) ∧ intClique A (φ.symm y) = intClique A x ∧
      rankIn (intClique B y) y = rankIn (intClique A x) x := by
    intro x hx
    have hnx : ¬ isApex A x := fun h => by rw [(isApexBool_iff A x).mpr h] at hx; cases hx
    have hnφx : ¬ isApex B (φ x) := fun h => hnx ((hφ_ap x).mpr h)
    have hxin : intClique A x x = true := by
      have hsx := compApex_spec hA231 x
      have hlt : compApex A x < x := by
        have hne : x ≠ compApex A x := fun h => hnx (h ▸ hsx.1)
        have h1 := hsx.2.1; have h2 : x.val ≠ (compApex A x).val := fun h => hne (Fin.ext h)
        simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
      rw [intClique_iff hA231 hnx]; exact ⟨hlt, hsx.2.2, Or.inl rfl⟩
    have hr_lt : rankIn (intClique A x) x < finCount (intClique B (φ x)) := by
      rw [← hcl_cnt x]; exact rankIn_lt_finCount _ hxin
    have hy_def : ψFun x = nthOf (intClique B (φ x)) (rankIn (intClique A x) x) hr_lt := by
      dsimp only [ψFun]; simp only [hx, Bool.false_eq_true, ↓reduceDIte]
    have hy_in : intClique B (φ x) (ψFun x) = true := by
      rw [hy_def]; exact nthOf_mem _ _ _
    have hst := intClique_symm_trans hB231 hB4312 hnφx hy_in
    have hny_b : isApexBool B (ψFun x) = false := by
      cases h : isApexBool B (ψFun x); rfl; exact absurd ((isApexBool_iff B _).mp h) hst.1
    have hcl_eqB : intClique B (ψFun x) = intClique B (φ x) := hst.2.symm
    have hcl_eqA : intClique A (φ.symm (ψFun x)) = intClique A x := by
      funext z
      rw [hcl_φ (φ.symm (ψFun x)) z, apply_symm, hcl_eqB, ← hcl_φ x z]
    have hrk : rankIn (intClique B (ψFun x)) (ψFun x) = rankIn (intClique A x) x := by
      rw [hcl_eqB, hy_def, rankIn_nthOf]
    exact ⟨hny_b, hy_in, hcl_eqB, hcl_eqA, hrk⟩
  have hleft : ∀ x, ψInv (ψFun x) = x := by
    intro x
    by_cases hx : isApexBool A x = true
    · have hy_def : ψFun x = nthOf (isApexBool B) (rankIn (isApexBool A) x)
          (by rw [← hap_cnt]; exact rankIn_lt_finCount _ hx) := by
        dsimp only [ψFun]; simp only [hx, ↓reduceDIte]
      have hy_ap : isApexBool B (ψFun x) = true := by rw [hy_def]; exact nthOf_mem _ _ _
      dsimp only [ψInv]
      simp only [hy_ap, ↓reduceDIte]
      have hr : rankIn (isApexBool B) (ψFun x) = rankIn (isApexBool A) x := by
        rw [hy_def, rankIn_nthOf]
      simp only [hr]
      exact nthOf_rankIn (isApexBool A) hx
    · have hxf : isApexBool A x = false := by cases h : isApexBool A x; rfl; exact absurd h hx
      have hnx : ¬ isApex A x := fun h => hx ((isApexBool_iff A x).mpr h)
      have ⟨hny_b, _, _, hcl_eqA, hrk⟩ := hψ_nonapex x hxf
      dsimp only [ψInv]
      simp only [hny_b, Bool.false_eq_true, ↓reduceDIte]
      have hxin : intClique A x x = true := by
        have hsx := compApex_spec hA231 x
        have hlt : compApex A x < x := by
          have hne : x ≠ compApex A x := fun h => hnx (h ▸ hsx.1)
          have h1 := hsx.2.1; have h2 : x.val ≠ (compApex A x).val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
        rw [intClique_iff hA231 hnx]; exact ⟨hlt, hsx.2.2, Or.inl rfl⟩
      simp only [hcl_eqA, hrk]
      exact nthOf_rankIn (intClique A x) hxin
  have hright : ∀ y, ψFun (ψInv y) = y := by
    intro y
    by_cases hy : isApexBool B y = true
    · have hx_def : ψInv y = nthOf (isApexBool A) (rankIn (isApexBool B) y)
          (by rw [hap_cnt]; exact rankIn_lt_finCount _ hy) := by
        dsimp only [ψInv]; simp only [hy, ↓reduceDIte]
      have hx_ap : isApexBool A (ψInv y) = true := by rw [hx_def]; exact nthOf_mem _ _ _
      dsimp only [ψFun]
      simp only [hx_ap, ↓reduceDIte]
      have hr : rankIn (isApexBool A) (ψInv y) = rankIn (isApexBool B) y := by
        rw [hx_def, rankIn_nthOf]
      simp only [hr]
      exact nthOf_rankIn (isApexBool B) hy
    · have hyf : isApexBool B y = false := by cases h : isApexBool B y; rfl; exact absurd h hy
      have hny : ¬ isApex B y := fun h => hy ((isApexBool_iff B y).mpr h)
      have hnφy : ¬ isApex A (φ.symm y) := fun h => hny ((hφ_symm_ap y).mpr h)
      have hyin : intClique B y y = true := by
        have hsy := compApex_spec hB231 y
        have hlt : compApex B y < y := by
          have hne : y ≠ compApex B y := fun h => hny (h ▸ hsy.1)
          have h1 := hsy.2.1; have h2 : y.val ≠ (compApex B y).val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
        rw [intClique_iff hB231 hny]; exact ⟨hlt, hsy.2.2, Or.inl rfl⟩
      have hcnt_inv : finCount (intClique A (φ.symm y)) = finCount (intClique B y) := by
        simpa [apply_symm] using hcl_cnt (φ.symm y)
      have hr_lt : rankIn (intClique B y) y < finCount (intClique A (φ.symm y)) := by
        rw [hcnt_inv]; exact rankIn_lt_finCount _ hyin
      have hx_def : ψInv y = nthOf (intClique A (φ.symm y)) (rankIn (intClique B y) y) hr_lt := by
        dsimp only [ψInv]; simp only [hyf, Bool.false_eq_true, ↓reduceDIte]
      have hx_in : intClique A (φ.symm y) (ψInv y) = true := by rw [hx_def]; exact nthOf_mem _ _ _
      have hst := intClique_symm_trans hA231 hA4312 hnφy hx_in
      have hnx_b : isApexBool A (ψInv y) = false := by
        cases h : isApexBool A (ψInv y); rfl; exact absurd ((isApexBool_iff A _).mp h) hst.1
      have hcl_eqA : intClique A (ψInv y) = intClique A (φ.symm y) := hst.2.symm
      have hcl_eqB : intClique B (φ (ψInv y)) = intClique B y := by
        funext z
        have h1 := hcl_φ (ψInv y) (φ.symm z)
        rw [apply_symm] at h1
        rw [← h1, hcl_eqA, hcl_φ (φ.symm y) (φ.symm z), apply_symm, apply_symm]
      have hrk : rankIn (intClique A (ψInv y)) (ψInv y) = rankIn (intClique B y) y := by
        rw [hcl_eqA, hx_def, rankIn_nthOf]
      dsimp only [ψFun]
      simp only [hnx_b, Bool.false_eq_true, ↓reduceDIte]
      simp only [hcl_eqB, hrk]
      exact nthOf_rankIn (intClique B y) hyin
  let ψ : Perm m := ⟨ψFun, ψInv, hleft, hright⟩
  -- Helper: `(A x).val + 1 = m ↔ isApex A x ∧ rankIn (isApexBool A) x + 1 = finCount (isApexBool A)`!
  have hexit_char : ∀ (P : Perm m), Avoids231 P → ∀ x : Fin m,
      (P x).val + 1 = m ↔ isApexBool P x = true ∧ rankIn (isApexBool P) x + 1 = finCount (isApexBool P) := by
    intro P hP231 x
    constructor
    · intro hmax
      have hap : isApex P x := fun i hi => by
        have : (P i).val < m := (P i).isLt
        have hne : (P i).val ≠ (P x).val := fun h => by
          have := congrArg Fin.val (P.injective (Fin.ext h)); simp only [Fin.lt_def] at hi; omega
        simp only [Fin.lt_def]; omega
      have hapb : isApexBool P x = true := (isApexBool_iff P x).mpr hap
      refine ⟨hapb, ?_⟩
      -- No apex `q > x`: any `q > x` would satisfy `P q > P x = m - 1`, impossible!
      have hlast : ∀ q : Fin m, isApexBool P q = true → q ≤ x := by
        intro q hq
        apply Classical.byContradiction
        intro hgt
        have hxq : x < q := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
        have h1 := ((isApexBool_iff P q).mp hq) x hxq
        have h2 := (P q).isLt
        simp only [Fin.lt_def] at h1; omega
      have hsplit : ∀ y : Fin m, isApexBool P y = ((isApexBool P y && decide (y < x)) || decide (y = x)) := by
        intro y
        by_cases hyx : y = x
        · subst hyx; simp [hapb]
        · cases hy : isApexBool P y
          · simp [hyx]
          · have hle := hlast y hy
            have hlt : y < x := by
              have : y.val ≠ x.val := fun h => hyx (Fin.ext h)
              simp only [Fin.lt_def, Fin.le_def] at hle ⊢; omega
            simp [hlt]
      rw [finCount_congr _ _ hsplit, finCount_or_disjoint, finCount_eq_single]; rfl
      intro y ⟨h1, h2⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; subst h2; simp only [Fin.lt_def] at h1; omega
    · rintro ⟨hapb, hlast⟩
      have hap := (isApexBool_iff P x).mp hapb
      apply Classical.byContradiction
      intro hne
      have hlt : (P x).val + 1 < m := by have := (P x).isLt; omega
      let q : Fin m := ⟨(P x).val + 1, hlt⟩
      have hqap : isApexBool P q = true := (isApexBool_iff P q).mpr ((apex_component hP231 hap).2.2 hlt)
      have hxle : x ≤ P x := (apex_component hP231 hap).1
      have hxq : x < q := by simp only [Fin.lt_def, Fin.le_def, q] at hxle ⊢; omega
      have hrm := rankIn_strict_mono (isApexBool P) hapb hxq
      have hrl := rankIn_lt_finCount (isApexBool P) hqap
      omega
  -- Helper: for any apex `x` with `(P x).val + 1 < m`, `q = ⟨(P x).val + 1, _⟩` is the NEXT apex (rank + 1)!
  have hnext_apex : ∀ (P : Perm m), Avoids231 P → ∀ (x : Fin m),
      isApexBool P x = true → ∀ (hxlt : (P x).val + 1 < m),
      isApexBool P ⟨(P x).val + 1, hxlt⟩ = true ∧
      rankIn (isApexBool P) ⟨(P x).val + 1, hxlt⟩ = rankIn (isApexBool P) x + 1 := by
    intro P hP231 x hx hxlt
    have hap := (isApexBool_iff P x).mp hx
    let q : Fin m := ⟨(P x).val + 1, hxlt⟩
    have hqap : isApexBool P q = true := (isApexBool_iff P q).mpr ((apex_component hP231 hap).2.2 hxlt)
    have hxle := (apex_component hP231 hap).1
    have hxq : x < q := by simp only [Fin.lt_def, Fin.le_def, q] at hxle ⊢; omega
    -- No apex strictly between `x` and `q` (any `y` with `x < y ≤ P x` has `P y < P x`!)
    have hnone : ∀ y : Fin m, x < y → y < q → isApexBool P y = false := by
      intro y hxy hyq
      cases hy : isApexBool P y
      · rfl
      · exfalso
        have hy_le : y ≤ P x := by simp only [Fin.lt_def, Fin.le_def, q] at hyq ⊢; omega
        have h1 := (apex_component hP231 hap).2.1 y hxy hy_le
        have h2 := ((isApexBool_iff P y).mp hy) x hxy
        simp only [Fin.lt_def] at h1 h2; omega
    have hsplit : ∀ y : Fin m, (isApexBool P y && decide (y < q)) =
        ((isApexBool P y && decide (y < x)) || decide (y = x)) := by
      intro y
      by_cases hyx : y = x
      · subst hyx; simp [hx, hxq]
      · by_cases hlt : y < x
        · have hyq : y < q := Nat.lt_trans hlt hxq
          simp [hlt, hyq, hyx]
        · have hxy : x < y := by
            have : y.val ≠ x.val := fun h => hyx (Fin.ext h)
            simp only [Fin.lt_def] at hlt ⊢; omega
          by_cases hyq : y < q
          · simp [hlt, hyq, hyx, hnone y hxy hyq]
          · simp [hlt, hyq, hyx]
    refine ⟨hqap, ?_⟩
    unfold rankIn
    rw [finCount_congr _ _ hsplit, finCount_or_disjoint, finCount_eq_single]
    intro y ⟨h1, h2⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; subst h2; simp only [Fin.lt_def] at h1; omega
  -- Now prove the 3 conditions of `ShiftPlusEquiv A B` for `ψ`!
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- Condition 1: `ψ 0 = 0`
    intro h0
    have h0A : isApexBool A ⟨0, h0⟩ = true := (isApexBool_iff A _).mpr (fun i hi => by simp only [Fin.lt_def] at hi; omega)
    have h0B : isApexBool B ⟨0, h0⟩ = true := (isApexBool_iff B _).mpr (fun i hi => by simp only [Fin.lt_def] at hi; omega)
    have hr0A : rankIn (isApexBool A) ⟨0, h0⟩ = 0 := by
      have : ∀ y : Fin m, (isApexBool A y && decide (y < ⟨0, h0⟩)) = false := by
        intro y; simp [Fin.lt_def]
      unfold rankIn; rw [finCount_congr _ _ this]; simp [finCount]
    have hr0B : rankIn (isApexBool B) ⟨0, h0⟩ = 0 := by
      have : ∀ y : Fin m, (isApexBool B y && decide (y < ⟨0, h0⟩)) = false := by
        intro y; simp [Fin.lt_def]
      unfold rankIn; rw [finCount_congr _ _ this]; simp [finCount]
    change ψFun ⟨0, h0⟩ = ⟨0, h0⟩
    dsimp only [ψFun]; simp only [h0A, ↓reduceDIte]
    have hreq : rankIn (isApexBool A) ⟨0, h0⟩ = rankIn (isApexBool B) ⟨0, h0⟩ := hr0A.trans hr0B.symm
    simp only [hreq]
    exact nthOf_rankIn (isApexBool B) h0B
  · -- Condition 2: exit `(A x).val + 1 = m ↔ (B (ψ x)).val + 1 = m`
    intro x
    rw [hexit_char A hA231 x, hexit_char B hB231 (ψ x)]
    by_cases hx : isApexBool A x = true
    · have hy_def : ψ x = nthOf (isApexBool B) (rankIn (isApexBool A) x)
          (by rw [← hap_cnt]; exact rankIn_lt_finCount _ hx) := by
        change ψFun x = _; dsimp only [ψFun]; simp only [hx, ↓reduceDIte]
      have hy_ap : isApexBool B (ψ x) = true := by rw [hy_def]; exact nthOf_mem _ _ _
      have hr : rankIn (isApexBool B) (ψ x) = rankIn (isApexBool A) x := by
        rw [hy_def, rankIn_nthOf]
      simp [hx, hy_ap, hr, hap_cnt]
    · have hxf : isApexBool A x = false := by cases h : isApexBool A x; rfl; exact absurd h hx
      have ⟨hny_b, _, _, _, _⟩ := hψ_nonapex x hxf
      have hny_b' : isApexBool B (ψ x) = false := hny_b
      simp [hxf, hny_b']
  · -- Condition 3: `ψ ⟨(A x).val + 1, hx⟩ = ⟨(B (ψ x)).val + 1, hbx⟩`
    intro x hx hbx
    by_cases hap : isApexBool A x = true
    · -- Apex case: `x` maps to `y = ψ x` (same apex rank `r`), so `A x + 1` and `B y + 1` both have apex rank `r + 1`!
      have hy_def : ψ x = nthOf (isApexBool B) (rankIn (isApexBool A) x)
          (by rw [← hap_cnt]; exact rankIn_lt_finCount _ hap) := by
        change ψFun x = _; dsimp only [ψFun]; simp only [hap, ↓reduceDIte]
      have hy_ap : isApexBool B (ψ x) = true := by rw [hy_def]; exact nthOf_mem _ _ _
      have hr_xy : rankIn (isApexBool B) (ψ x) = rankIn (isApexBool A) x := by
        rw [hy_def, rankIn_nthOf]
      have ⟨hAnext_ap, hAnext_rk⟩ := hnext_apex A hA231 x hap hx
      have ⟨hBnext_ap, hBnext_rk⟩ := hnext_apex B hB231 (ψ x) hy_ap hbx
      change ψFun ⟨(A x).val + 1, hx⟩ = ⟨(B (ψ x)).val + 1, hbx⟩
      dsimp only [ψFun]; simp only [hAnext_ap, ↓reduceDIte]
      have hr_eq : rankIn (isApexBool A) ⟨(A x).val + 1, hx⟩ =
                   rankIn (isApexBool B) ⟨(B (ψ x)).val + 1, hbx⟩ := by
        rw [hAnext_rk, hBnext_rk, hr_xy]
      simp only [hr_eq]
      exact nthOf_rankIn (isApexBool B) hBnext_ap
    · -- Non-apex case: BOTH `A x + 1` and `B (ψ x) + 1` stay in their respective interior cliques and reverse rank!
      have hxf : isApexBool A x = false := by cases h : isApexBool A x; rfl; exact absurd h hap
      have hnx : ¬ isApex A x := fun h => hap ((isApexBool_iff A x).mpr h)
      have ⟨hny_b, _, hcl_eqB, _, hrk_xy⟩ := hψ_nonapex x hxf
      have hny : ¬ isApex B (ψ x) := fun h => by rw [(isApexBool_iff B _).mpr h] at hny_b; cases hny_b
      have ⟨_, hAx_inC, hAx_rk⟩ := interior_shift_reverses_rank hA231 hA4312 hnx
      have ⟨_, hBy_inC, hBy_rk⟩ := interior_shift_reverses_rank hB231 hB4312 hny
      let x' : Fin m := ⟨(A x).val + 1, hx⟩
      let y' : Fin m := ⟨(B (ψ x)).val + 1, hbx⟩
      have hstA := intClique_symm_trans hA231 hA4312 hnx hAx_inC
      have hnx'_b : isApexBool A x' = false := by
        cases h : isApexBool A x'; rfl; exact absurd ((isApexBool_iff A _).mp h) hstA.1
      have hcl_x'A : intClique A x' = intClique A x := hstA.2.symm
      have hcl_x'B : intClique B (φ x') = intClique B (ψ x) := by
        funext z
        have h1 := hcl_φ x' (φ.symm z)
        rw [apply_symm] at h1
        rw [← h1, hcl_x'A, hcl_φ x (φ.symm z), apply_symm, hcl_eqB]
      have hcnt_eq : finCount (intClique A x) = finCount (intClique B (ψ x)) := by
        rw [hcl_eqB]; exact hcl_cnt x
      have hx'_rk : rankIn (intClique A x) x' + rankIn (intClique A x) x + 1 = finCount (intClique A x) := hAx_rk
      have hy'_rk : rankIn (intClique B (ψ x)) y' + rankIn (intClique B (ψ x)) (ψ x) + 1 = finCount (intClique B (ψ x)) := hBy_rk
      have hrk_xy' : rankIn (intClique B (ψ x)) (ψ x) = rankIn (intClique A x) x := hrk_xy
      have hrk_eq : rankIn (intClique A x') x' = rankIn (intClique B (ψ x)) y' := by
        rw [hcl_x'A]; omega
      change ψFun x' = y'
      dsimp only [ψFun]; simp only [hnx'_b, Bool.false_eq_true, ↓reduceDIte]
      simp only [hcl_x'B, hrk_eq]
      exact nthOf_rankIn (intClique B (ψ x)) hBy_inC

/-- Mirror theorem for `Av(312, 3421)`: `G_A ≅ G_B → ShiftMinusEquiv A B`! -/
theorem av312_3421_shiftMinusEquiv {m : Nat} {A B : Perm m}
    (hA312 : Avoids312 A) (hA3421 : Avoids3421 A)
    (hB312 : Avoids312 B) (hB3421 : Avoids3421 B)
    (hiso : GraphIso A B) : ShiftMinusEquiv A B := by
  apply shiftMinusEquiv_of_shiftPlusEquiv_revComp
  apply av231_4312_shiftPlusEquiv
    (avoids231_revComp hA312) (avoids4312_revComp hA3421)
    (avoids231_revComp hB312) (avoids4312_revComp hB3421)
  exact graphIso_trans (graphIso_symm_rel (graphIso_revComp A))
    (graphIso_trans hiso (graphIso_revComp B))

/-- Bonus: Layered permutations `Av(231, 312)` with isomorphic inversion graphs are conjugate!
    (Direct 10-line corollary: `A ∈ Av(231, 312)` means every connected component of `G_A` is a clique,
    and `A` reverses each clique! Even simpler: apply `av231_4312_shiftPlusEquiv`? Actually direct 15-line proof!) -/
theorem layered_graphIso_conjugate {m : Nat} {A B : Perm m}
    (hA231 : Avoids231 A) (hA312 : Avoids312 A)
    (hB231 : Avoids231 B) (hB312 : Avoids312 B)
    (hiso : GraphIso A B) : Conjugate A B := by
  -- In `Av(231, 312)`, EVERY component `[p, A p]` is a clique, so `A` is literally `x ↦ p + A p - x`!
  -- Wait: `1 ⊖ A` is in `Av(231, 4312)` if we prepend `m`... NO, even simpler:
  -- For `A ∈ Av(231, 312)`, every `p` apex has `A` strictly decreasing on `[p, A p]`!
  -- So `A x = compApex A x + A (compApex A x) - x`, which reverses rank inside `comp(x)`!
  -- Let `compPred P x y := decide (compApex P y = compApex P x)`.
  -- Map `x` to `nthOf (compPred B (φ x)) (rankIn (compPred A x) x)`!
  rcases hiso with ⟨φ, hφ⟩
  have hcomp_φ : ∀ u v, compApex A u = compApex A v ↔ compApex B (φ u) = compApex B (φ v) := by
    intro u v
    rw [← reach_iff_compApex_eq hA231, ← reach_iff_compApex_eq hB231]
    constructor
    · intro hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih => exact Graph.Reach.step ih (by change B.invAdj _ _ = true; rw [← hφ]; exact hadj)
    · intro hr
      have hback : ∀ a b, (Graph.invGraph B).Reach a b → (Graph.invGraph A).Reach (φ.symm a) (φ.symm b) := by
        intro a b h; induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih => exact Graph.Reach.step ih (by change A.invAdj _ _ = true; rw [hφ, apply_symm, apply_symm]; exact hadj)
      simpa [symm_apply] using hback (φ u) (φ v) hr
  -- Key property of `P ∈ Av(231, 312)`: inside `[p, P p]`, `P` is strictly decreasing,
  -- so `(P x).val = p.val + (P p).val - x.val`!
  have hdec : ∀ (P : Perm m), Avoids231 P → Avoids312 P → ∀ x : Fin m,
      compApex P (P x) = compApex P x ∧
      (P x).val + x.val = (compApex P x).val + (P (compApex P x)).val := by
    intro P h231 h312 x
    let p := compApex P x
    have hs : isApex P p ∧ p ≤ x ∧ x ≤ P p := compApex_spec h231 x
    have hc := apex_component h231 hs.1
    -- For any `a < b` in `[p, P p]`, `P b < P a`!
    have hstrict : ∀ a b : Fin m, p ≤ a → a < b → b ≤ P p → P b < P a := by
      intro a b hpa hab hbp
      by_cases hap : a = p
      · subst hap; exact (hc.2.1 b hab hbp).2
      · have hpa' : p < a := by
          have : a.val ≠ p.val := fun h => hap (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at hpa ⊢; omega
        have hAa := (hc.2.1 a hpa' (by simp only [Fin.lt_def, Fin.le_def] at hab hbp ⊢; omega)).2
        have hAb := (hc.2.1 b (Nat.lt_trans hpa' hab) hbp).2
        apply Classical.byContradiction
        intro hge
        have hne : (P a).val ≠ (P b).val := fun h => by
          have := congrArg Fin.val (P.injective (Fin.ext h)); simp only [Fin.lt_def] at hab; omega
        exact h312 ⟨p, a, b, hpa', hab, by simp only [Fin.lt_def] at hge ⊢; omega, hAb⟩
    -- Therefore `P` maps `[p, P p]` bijectively onto `[p, P p]` reversing order!
    have hPx_bounds : p ≤ P x ∧ P x ≤ P p := by
      by_cases hxp : x = p
      · rw [hxp]; exact ⟨hc.1, Nat.le_refl _⟩
      · have hlt : p < x := by
          have : x.val ≠ p.val := fun h => hxp (Fin.ext h)
          simp only [Fin.lt_def, Fin.le_def] at hs ⊢; omega
        have h := hc.2.1 x hlt hs.2.2
        exact ⟨h.1, by simp only [Fin.lt_def, Fin.le_def] at h ⊢; omega⟩
    have hPx_comp : compApex P (P x) = p := by
      apply (reach_iff_compApex_eq h231 (P x) x).mp
      have h1 : (Graph.invGraph P).Reach p (P x) := by
        by_cases h : P x = p
        · rw [h]; exact Graph.Reach.refl _
        · have hlt : p < P x := by
            have : (P x).val ≠ p.val := fun he => h (Fin.ext he)
            simp only [Fin.lt_def, Fin.le_def] at hPx_bounds ⊢; omega
          have hv := hc.2.1 (P x) hlt hPx_bounds.2
          exact Graph.Reach.step (Graph.Reach.refl p) (by simp [Graph.invGraph, invAdj, hlt, hv.2])
      have h2 : (Graph.invGraph P).Reach p x :=
        (reach_iff_compApex_eq h231 p x).mpr (compApex_of_isApex h231 hs.1)
      exact Graph.reach_trans (Graph.reach_symm h1) h2
    -- For every `z`, `P z < P x ↔ (z < p) ∨ (x < z ∧ z ≤ P p)`!
    have hiff : ∀ z : Fin m, decide (P z < P x) = (decide (z < p) || decide (x < z ∧ z ≤ P p)) := by
      intro z
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases hzp : z < p
      · have hPz : P z < p := (apex_preserves_prefix h231 hs.1 z).mp hzp
        have hlt : P z < P x := by simp only [Fin.lt_def, Fin.le_def] at hPz hPx_bounds ⊢; omega
        exact ⟨fun _ => Or.inl hzp, fun _ => hlt⟩
      · have hpz : p ≤ z := by simp only [Fin.lt_def, Fin.le_def] at hzp ⊢; omega
        by_cases hzm : z ≤ P p
        · by_cases hxz : x < z
          · exact ⟨fun _ => Or.inr ⟨hxz, hzm⟩, fun _ => hstrict x z hs.2.1 hxz hzm⟩
          · have hnot : ¬ P z < P x := by
              by_cases hzx : z = x
              · subst hzx; simp only [Fin.lt_def]; omega
              · have hzx' : z < x := by
                  have : z.val ≠ x.val := fun h => hzx (Fin.ext h)
                  simp only [Fin.lt_def] at hxz ⊢; omega
                have := hstrict z x hpz hzx' hs.2.2
                simp only [Fin.lt_def] at this ⊢; omega
            exact ⟨fun h => absurd h hnot, fun h => by rcases h with h1 | ⟨h1, _⟩; exact absurd h1 hzp; exact absurd h1 hxz⟩
        · have hq_lt : (P p).val + 1 < m := by have := z.isLt; simp only [Fin.le_def] at hzm; omega
          let q : Fin m := ⟨(P p).val + 1, hq_lt⟩
          have hq_ap : isApex P q := hc.2.2 hq_lt
          have hqz : q ≤ z := by simp only [Fin.le_def, q] at hzm ⊢; omega
          have hPz_ge : q ≤ P z := by
            apply Classical.byContradiction
            intro hlt
            have h1 : z < q := (apex_preserves_prefix h231 hq_ap z).mpr
              (by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega)
            simp only [Fin.lt_def, Fin.le_def] at h1 hqz; omega
          have hnot : ¬ P z < P x := by simp only [Fin.lt_def, Fin.le_def, q] at hPz_ge hPx_bounds ⊢; omega
          exact ⟨fun h => absurd h hnot, fun h => by rcases h with h1 | ⟨_, h2⟩; exact absurd h1 hzp; exact absurd h2 hzm⟩
    have hPx_val : (P x).val = finCount (fun z => decide (P z < P x)) := by
      have h1 := finCount_eq_of_bij (fun z => decide (P z < P x)) (fun z => decide (z < P x)) P P.symm
        (fun z hz => ⟨hz, symm_apply P z⟩)
        (fun z hz => ⟨by simpa [apply_symm] using hz, apply_symm P z⟩)
      rw [h1]; simpa [Fin.lt_def] using (finCount_lt (m := m) (P x).val (by omega)).symm
    have hcnt : (P x).val = p.val + ((P p).val - x.val) := by
      rw [hPx_val, finCount_congr _ _ hiff, finCount_or_disjoint]
      · have h1 : finCount (fun z : Fin m => decide (z < p)) = p.val := by
          simpa [Fin.lt_def] using finCount_lt (m := m) p.val (by omega)
        -- Count `{z : x < z ≤ P p}` = `(P p).val - x.val`!
        have h2 : finCount (fun z : Fin m => decide (x < z ∧ z ≤ P p)) = (P p).val - x.val := by
          have hsp : ∀ z : Fin m, decide (z.val < (P p).val + 1) =
              (decide (z.val < x.val + 1) || decide (x < z ∧ z ≤ P p)) := by
            intro z; apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.lt_def, Fin.le_def]
            have hle := hs.2.2; simp only [Fin.le_def] at hle; omega
          have htot := finCount_lt (m := m) ((P p).val + 1) (by have := (P p).isLt; omega)
          rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
          · rw [finCount_lt (m := m) (x.val + 1) (by have := x.isLt; omega)] at htot; omega
          · intro z ⟨ha, hb⟩; simp only [decide_eq_true_eq, Fin.lt_def, Fin.le_def] at ha hb; omega
        rw [h1, h2]
      · intro z ⟨ha, hb⟩
        simp only [decide_eq_true_eq, Fin.lt_def] at ha hb
        have hle := hs.2.1; simp only [Fin.le_def] at hle; omega
    have hxle_Pp : x.val ≤ (P p).val := hs.2.2
    exact ⟨hPx_comp, by change (P x).val + x.val = p.val + (P p).val; omega⟩
  -- Now construct `γ : Perm m` sending `x` to the element of `B`'s component of `φ x` at the SAME offset!
  let cPred : ∀ (P : Perm m), Fin m → Fin m → Bool := fun P x y => decide (compApex P y = compApex P x)
  have hcomp_cnt : ∀ x, finCount (cPred A x) = finCount (cPred B (φ x)) := fun x =>
    finCount_eq_of_bij _ _ φ φ.symm
      (fun y hy => ⟨by simp only [cPred, decide_eq_true_eq] at hy ⊢; exact (hcomp_φ y x).mp hy, symm_apply φ y⟩)
      (fun z hz => ⟨by simp only [cPred, decide_eq_true_eq] at hz ⊢; exact (hcomp_φ (φ.symm z) x).mpr (by rw [apply_symm]; exact hz), apply_symm φ z⟩)
  -- For `P ∈ Av(231)`, `cPred P x y = true ↔ compApex P x ≤ y ∧ y ≤ P (compApex P x)`!
  have hcPred_iff : ∀ (P : Perm m), Avoids231 P → ∀ x y : Fin m,
      cPred P x y = true ↔ compApex P x ≤ y ∧ y ≤ P (compApex P x) := by
    intro P h231 x y
    simp only [cPred, decide_eq_true_eq]
    constructor
    · intro h; rw [← h]; exact ⟨(compApex_spec h231 y).2.1, (compApex_spec h231 y).2.2⟩
    · rintro ⟨h1, h2⟩
      apply (reach_iff_compApex_eq h231 y x).mp
      have hp := (compApex_spec h231 x).1
      have hpy : (Graph.invGraph P).Reach (compApex P x) y := by
        by_cases h : y = compApex P x
        · rw [h]; exact Graph.Reach.refl _
        · have hlt : compApex P x < y := by
            have : y.val ≠ (compApex P x).val := fun he => h (Fin.ext he)
            simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; omega
          have hv := (apex_component h231 hp).2.1 y hlt h2
          exact Graph.Reach.step (Graph.Reach.refl _) (by simp [Graph.invGraph, invAdj, hlt, hv.2])
      have hpx : (Graph.invGraph P).Reach (compApex P x) x :=
        (reach_iff_compApex_eq h231 (compApex P x) x).mpr (compApex_of_isApex h231 hp)
      exact Graph.reach_trans (Graph.reach_symm hpy) hpx
  -- And `rankIn (cPred P x) y = y.val - (compApex P x).val` and `finCount (cPred P x) = (P (compApex P x)).val + 1 - (compApex P x).val`!
  have hcPred_rank : ∀ (P : Perm m), Avoids231 P → ∀ x y : Fin m, cPred P x y = true →
      rankIn (cPred P x) y = y.val - (compApex P x).val ∧
      finCount (cPred P x) = (P (compApex P x)).val + 1 - (compApex P x).val := by
    intro P h231 x y hy
    have hys := (hcPred_iff P h231 x y).mp hy
    have hlt_eq : ∀ z : Fin m, decide (z.val < y.val) =
        (decide (z.val < (compApex P x).val) || (cPred P x z && decide (z < y))) := by
      intro z; apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hcPred_iff P h231 x z, Fin.lt_def, Fin.le_def]
      simp only [Fin.le_def] at hys; omega
    have hr : rankIn (cPred P x) y = y.val - (compApex P x).val := by
      have htot := finCount_lt (m := m) y.val (by omega)
      rw [finCount_congr _ _ hlt_eq, finCount_or_disjoint] at htot
      · rw [finCount_lt (m := m) (compApex P x).val (by omega)] at htot; unfold rankIn; omega
      · intro z ⟨h1, h2⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hcPred_iff P h231 x z, Fin.le_def] at h1 h2; omega
    have htot_eq : ∀ z : Fin m, decide (z.val < (P (compApex P x)).val + 1) =
        (decide (z.val < (compApex P x).val) || cPred P x z) := by
      intro z; apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, hcPred_iff P h231 x z, Fin.le_def]
      have := (apex_component h231 (compApex_spec h231 x).1).1
      simp only [Fin.le_def] at this; omega
    have hsz : finCount (cPred P x) = (P (compApex P x)).val + 1 - (compApex P x).val := by
      have htot := finCount_lt (m := m) ((P (compApex P x)).val + 1) (by have := (P (compApex P x)).isLt; omega)
      rw [finCount_congr _ _ htot_eq, finCount_or_disjoint] at htot
      · rw [finCount_lt (m := m) (compApex P x).val (by omega)] at htot; omega
      · intro z ⟨h1, h2⟩
        simp only [decide_eq_true_eq, hcPred_iff P h231 x z, Fin.le_def] at h1 h2; omega
    exact ⟨hr, hsz⟩
  -- Build `γ`!
  let γFun : Fin m → Fin m := fun x =>
    nthOf (cPred B (φ x)) (rankIn (cPred A x) x)
      (by rw [← hcomp_cnt x]; exact rankIn_lt_finCount _ (by simp [cPred]))
  let γInv : Fin m → Fin m := fun y =>
    nthOf (cPred A (φ.symm y)) (rankIn (cPred B y) y)
      (by have h := hcomp_cnt (φ.symm y); rw [apply_symm] at h; rw [h]; exact rankIn_lt_finCount _ (by simp [cPred]))
  have hγ_comp : ∀ x, compApex B (γFun x) = compApex B (φ x) := fun x => by
    have hm : cPred B (φ x) (γFun x) = true := nthOf_mem _ _ _
    simpa [cPred] using hm
  have hγ_left : ∀ x, γInv (γFun x) = x := by
    intro x
    have hceB : cPred B (γFun x) = cPred B (φ x) := by funext z; simp [cPred, hγ_comp x]
    have hceA : cPred A (φ.symm (γFun x)) = cPred A x := by
      funext z; simp only [cPred]; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [hcomp_φ z (φ.symm (γFun x)), hcomp_φ z x, apply_symm, hγ_comp x]
    have hr : rankIn (cPred B (γFun x)) (γFun x) = rankIn (cPred A x) x := by
      rw [hceB]; exact rankIn_nthOf _ _ _
    dsimp only [γInv]; simp only [hceA, hr]
    exact nthOf_rankIn (cPred A x) (by simp [cPred])
  have hγ_right : ∀ y, γFun (γInv y) = y := by
    intro y
    have hceA : compApex A (γInv y) = compApex A (φ.symm y) := by
      have hm : cPred A (φ.symm y) (γInv y) = true := nthOf_mem _ _ _
      simpa [cPred] using hm
    have hceA' : cPred A (γInv y) = cPred A (φ.symm y) := by funext z; simp [cPred, hceA]
    have hceB : cPred B (φ (γInv y)) = cPred B y := by
      funext z; simp only [cPred]; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have h1 := (hcomp_φ (γInv y) (φ.symm y)).mp hceA
      rw [apply_symm] at h1; rw [h1]
    have hr : rankIn (cPred A (γInv y)) (γInv y) = rankIn (cPred B y) y := by
      rw [hceA']; exact rankIn_nthOf _ _ _
    dsimp only [γFun]; simp only [hceB, hr]
    exact nthOf_rankIn (cPred B y) (by simp [cPred])
  refine ⟨⟨γFun, γInv, hγ_left, hγ_right⟩, fun x => ?_⟩
  change B (γFun x) = γFun (A x)
  have hAx_d := hdec A hA231 hA312 x
  have hBy_d := hdec B hB231 hB312 (γFun x)
  have hAx_cA : cPred A (A x) = cPred A x := by funext z; simp [cPred, hAx_d.1]
  have hAx_cB : cPred B (φ (A x)) = cPred B (φ x) := by
    funext z; simp only [cPred]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [(hcomp_φ (A x) x).mp hAx_d.1]
  have hBy_in : cPred B (φ x) (B (γFun x)) = true := by
    simp only [cPred, decide_eq_true_eq]; rw [hBy_d.1, hγ_comp x]
  have hrA_x := hcPred_rank A hA231 x x (by simp [cPred])
  have hrA_Ax := hcPred_rank A hA231 x (A x) (by simp [cPred, hAx_d.1])
  have hrB_y := hcPred_rank B hB231 (φ x) (γFun x) (by simp [cPred, hγ_comp x])
  have hrB_By := hcPred_rank B hB231 (φ x) (B (γFun x)) hBy_in
  have hr_y_eq : rankIn (cPred B (φ x)) (γFun x) = rankIn (cPred A x) x := rankIn_nthOf _ _ _
  have hsz_eq : finCount (cPred A x) = finCount (cPred B (φ x)) := hcomp_cnt x
  -- Since `B (γFun x)` and `γFun (A x)` lie in the same component `cPred B (φ x)` and have the SAME rank, they are EQUAL!
  have hr_eq : rankIn (cPred B (φ x)) (B (γFun x)) = rankIn (cPred A (A x)) (A x) := by
    rw [hAx_cA, hrB_By.1, hrA_Ax.1]
    have hx_le := (compApex_spec hA231 x).2.1
    have hx_le2 := (compApex_spec hA231 x).2.2
    have hy_s := (hcPred_iff B hB231 (φ x) (γFun x)).mp (by simp [cPred, hγ_comp x])
    have hq_eq : compApex B (γFun x) = compApex B (φ x) := hγ_comp x
    rw [hq_eq] at hBy_d
    simp only [Fin.le_def] at hx_le hx_le2 hy_s
    omega
  dsimp only [γFun]
  simp only [hAx_cB, ← hr_eq]
  exact (nthOf_rankIn (cPred B (φ x)) hBy_in).symm

end Perm

end MTV
