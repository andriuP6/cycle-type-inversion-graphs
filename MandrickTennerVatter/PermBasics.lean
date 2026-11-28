import Std

/-!
# PermBasics: Permutations, Conjugacy, Cycle Type, Pattern Avoidance, and Inversion Graphs

Pure Lean 4 core formalization (zero external dependencies) supporting the proof of
Conjectures 8.3 and 8.5 of Mandrick, Tenner, and Vatter (arXiv:2611.33575, Nov 2026):
Cycle type (and hence cycle count / reflection length) is an inversion-graph invariant
for Av(3421, 4312).
-/

namespace MTV

/-- A permutation of `Fin n`, represented by forward and inverse maps. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

instance : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

namespace Perm

@[ext]
theorem ext {σ τ : Perm n} (h : ∀ x, σ x = τ x) : σ = τ := by
  cases σ with | mk f g hfg hgf =>
  cases τ with | mk f' g' hfg' hgf' =>
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := funext fun y => by
    have := hfg (g' y)
    rw [hgf'] at this
    exact this
  subst hg
  rfl

def id (n : Nat) : Perm n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun x := σ (τ x)
  invFun x := τ.invFun (σ.invFun x)
  left_inv x := by simp [σ.left_inv, τ.left_inv]
  right_inv x := by simp [σ.right_inv, τ.right_inv]

def symm {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

def rev (n : Nat) : Perm n where
  toFun x := ⟨n - 1 - x.val, by omega⟩
  invFun x := ⟨n - 1 - x.val, by omega⟩
  left_inv x := by apply Fin.ext; dsimp; omega
  right_inv x := by apply Fin.ext; dsimp; omega

def revComp {n : Nat} (σ : Perm n) : Perm n :=
  comp (rev n) (comp σ (rev n))

theorem injective {n : Nat} (σ : Perm n) {x y : Fin n} (h : σ x = σ y) : x = y := by
  have := congrArg σ.invFun h
  simpa [σ.left_inv] using this

@[simp] theorem apply_symm {n : Nat} (σ : Perm n) (x : Fin n) : σ (σ.symm x) = x := σ.right_inv x
@[simp] theorem symm_apply {n : Nat} (σ : Perm n) (x : Fin n) : σ.symm (σ x) = x := σ.left_inv x

theorem symm_symm {n : Nat} (σ : Perm n) : σ.symm.symm = σ := rfl
theorem rev_rev {n : Nat} (x : Fin n) : rev n (rev n x) = x := (rev n).left_inv x

theorem rev_lt_iff {n : Nat} (x y : Fin n) : rev n x < rev n y ↔ y < x := by
  simp only [rev, Fin.lt_def]
  omega

theorem revComp_apply {n : Nat} (σ : Perm n) (x : Fin n) :
    σ.revComp x = rev n (σ (rev n x)) := rfl

theorem revComp_revComp {n : Nat} (σ : Perm n) : σ.revComp.revComp = σ := by
  ext x; simp [revComp, comp, rev_rev]

theorem symm_revComp {n : Nat} (σ : Perm n) : σ.revComp.symm = σ.symm.revComp := by
  ext x; simp [revComp, comp, symm, rev]

/-- Iterating a permutation `k` times. -/
def iterate {n : Nat} (σ : Perm n) : Nat → Fin n → Fin n
  | 0, x => x
  | k + 1, x => σ (iterate σ k x)

theorem iterate_add {n : Nat} (σ : Perm n) (a b : Nat) (x : Fin n) :
    iterate σ (a + b) x = iterate σ a (iterate σ b x) := by
  induction a with
  | zero => simp [iterate]
  | succ a ih => rw [Nat.succ_add]; simp [iterate, ih]

theorem iterate_comm_apply {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    iterate σ k (σ x) = σ (iterate σ k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, ih]

theorem iterate_symm_cancel {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    iterate σ.symm k (iterate σ k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterate]
    rw [← iterate_comm_apply σ.symm k]
    rw [symm_apply, ih]

theorem iterate_symm_cancel_right {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    iterate σ k (iterate σ.symm k x) = x := by
  simpa [symm_symm] using iterate_symm_cancel σ.symm k x

/-- Pigeonhole principle for `Fin (m + 1) → Fin m`. -/
theorem not_injective_fin_succ : ∀ m, ¬ ∃ f : Fin (m + 1) → Fin m, Function.Injective f := by
  intro m
  induction m with
  | zero =>
    rintro ⟨f, _⟩
    exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ m ih =>
    rintro ⟨f, hf⟩
    apply ih
    let last : Fin (m + 2) := ⟨m + 1, by omega⟩
    refine ⟨fun i =>
      let y := f ⟨i.val, by omega⟩
      if h : y.val = m then
        ⟨(f last).val, by
          have hne : f ⟨i.val, by omega⟩ ≠ f last := fun heq => by
            have hval := congrArg Fin.val (hf heq)
            dsimp [last] at hval; omega
          have hfl : (f last).val ≠ m := fun heq => hne (Fin.ext (h.trans heq.symm))
          omega⟩
      else ⟨y.val, by omega⟩, ?_⟩
    intro i j hij
    dsimp at hij
    split at hij <;> split at hij
    · rename_i h1 h2
      have := congrArg Fin.val (hf (Fin.ext (h1.trans h2.symm)))
      exact Fin.ext this
    · rename_i h1 h2
      have hval := congrArg Fin.val hij
      dsimp at hval
      have := congrArg Fin.val (hf (Fin.ext hval))
      dsimp [last] at this; omega
    · rename_i h1 h2
      have hval := congrArg Fin.val hij
      dsimp at hval
      have := congrArg Fin.val (hf (Fin.ext hval))
      dsimp [last] at this; omega
    · rename_i h1 h2
      have hval := congrArg Fin.val hij
      dsimp at hval
      have := congrArg Fin.val (hf (Fin.ext hval))
      exact Fin.ext this

theorem exists_pos_iterate_eq {n : Nat} (σ : Perm n) (x : Fin n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ iterate σ k x = x := by
  have hnotinj : ¬ Function.Injective (fun i : Fin (n + 1) => iterate σ i.val x) :=
    fun hinj => not_injective_fin_succ n ⟨_, hinj⟩
  have hex : ∃ a b : Fin (n + 1), a ≠ b ∧ iterate σ a.val x = iterate σ b.val x := by
    apply Classical.byContradiction
    intro h
    apply hnotinj
    intro a b hab
    apply Classical.byContradiction
    intro hne
    exact h ⟨a, b, hne, hab⟩
  rcases hex with ⟨a, b, hne, hab⟩
  have hord : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun he => hne (Fin.ext he)
    omega
  rcases hord with hlt | hlt
  · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have hsplit : b.val = a.val + (b.val - a.val) := by omega
    rw [hsplit, iterate_add] at hab
    have hinv := congrArg (iterate σ.symm a.val) hab
    rw [iterate_symm_cancel, iterate_symm_cancel] at hinv
    exact hinv.symm
  · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
    have hsplit : a.val = b.val + (a.val - b.val) := by omega
    rw [hsplit, iterate_add] at hab
    have hinv := congrArg (iterate σ.symm b.val) hab
    rw [iterate_symm_cancel, iterate_symm_cancel] at hinv
    exact hinv

def cycleLenAux {n : Nat} (σ : Perm n) (x : Fin n) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    if iterate σ acc x = x then acc else cycleLenAux σ x fuel (acc + 1)

def cycleLen {n : Nat} (σ : Perm n) (x : Fin n) : Nat :=
  cycleLenAux σ x n 1

private theorem cycleLenAux_spec {n : Nat} (σ : Perm n) (x : Fin n) :
    ∀ fuel acc,
      (∀ j, 1 ≤ j → j < acc → iterate σ j x ≠ x) →
      (∃ k, acc ≤ k ∧ k ≤ acc + fuel ∧ iterate σ k x = x) →
      1 ≤ acc →
      let L := cycleLenAux σ x fuel acc
      acc ≤ L ∧ L ≤ acc + fuel ∧ iterate σ L x = x ∧
      (∀ j, 1 ≤ j → j < L → iterate σ j x ≠ x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc hlt ⟨k, hk1, hk2, hkeq⟩ _
    have : k = acc := by omega
    subst this
    simp only [cycleLenAux]
    exact ⟨Nat.le_refl _, by omega, hkeq, hlt⟩
  | succ fuel ih =>
    intro acc hlt hex hacc
    unfold cycleLenAux
    split
    · rename_i heq
      exact ⟨Nat.le_refl _, by omega, heq, hlt⟩
    · rename_i hne
      have hlt' : ∀ j, 1 ≤ j → j < acc + 1 → iterate σ j x ≠ x := by
        intro j hj1 hj2
        by_cases hja : j = acc
        · subst hja; exact hne
        · exact hlt j hj1 (by omega)
      have hex' : ∃ k, acc + 1 ≤ k ∧ k ≤ (acc + 1) + fuel ∧ iterate σ k x = x := by
        rcases hex with ⟨k, hk1, hk2, hkeq⟩
        have hkneq : k ≠ acc := fun h => hne (h ▸ hkeq)
        exact ⟨k, by omega, by omega, hkeq⟩
      have hres := ih (acc + 1) hlt' hex' (by omega)
      exact ⟨by omega, by omega, hres.2.2.1, hres.2.2.2⟩

theorem cycleLen_spec {n : Nat} (σ : Perm n) (x : Fin n) :
    1 ≤ cycleLen σ x ∧ cycleLen σ x ≤ n ∧
    iterate σ (cycleLen σ x) x = x ∧
    ∀ j, 1 ≤ j → j < cycleLen σ x → iterate σ j x ≠ x := by
  have hex := exists_pos_iterate_eq σ x
  have h := cycleLenAux_spec σ x n 1 (fun j hj1 hj2 => by omega)
    (by rcases hex with ⟨k, hk1, hk2, hkeq⟩; exact ⟨k, hk1, by omega, hkeq⟩) (by omega)
  exact ⟨h.1, by
    rcases hex with ⟨k, hk1, hk2, hkeq⟩
    by_cases hlt : k < cycleLen σ x
    · exact absurd hkeq (h.2.2.2 k hk1 hlt)
    · omega, h.2.2.1, h.2.2.2⟩

theorem cycleLen_eq_of_spec {n : Nat} {σ : Perm n} {x : Fin n} {L : Nat}
    (h1 : 1 ≤ L) (h2 : iterate σ L x = x) (h3 : ∀ j, 1 ≤ j → j < L → iterate σ j x ≠ x) :
    cycleLen σ x = L := by
  have hs := cycleLen_spec σ x
  by_cases hlt : cycleLen σ x < L
  · exact absurd hs.2.2.1 (h3 _ hs.1 hlt)
  · by_cases hgt : L < cycleLen σ x
    · exact absurd h2 (hs.2.2.2 L h1 hgt)
    · omega

theorem cycleLen_apply {n : Nat} (σ : Perm n) (x : Fin n) :
    cycleLen σ (σ x) = cycleLen σ x := by
  have hs := cycleLen_spec σ x
  apply cycleLen_eq_of_spec hs.1
  · rw [iterate_comm_apply, hs.2.2.1]
  · intro j hj1 hj2 heq
    rw [iterate_comm_apply] at heq
    exact hs.2.2.2 j hj1 hj2 (σ.injective heq)

theorem cycleLen_iterate {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    cycleLen σ (iterate σ k x) = cycleLen σ x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, cycleLen_apply, ih]

theorem iterate_mod_cycleLen {n : Nat} (σ : Perm n) (x : Fin n) (k : Nat) :
    iterate σ k x = iterate σ (k % cycleLen σ x) x := by
  have hs := cycleLen_spec σ x
  have hmul : ∀ q, iterate σ (q * cycleLen σ x) x = x := by
    intro q
    induction q with
    | zero => simp [iterate]
    | succ q ih => rw [Nat.succ_mul, iterate_add, hs.2.2.1, ih]
  have hdiv : k = k % cycleLen σ x + (k / cycleLen σ x) * cycleLen σ x := by
    have := Nat.div_add_mod k (cycleLen σ x)
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [hdiv, iterate_add, hmul]

theorem iterate_symm_cycleLen {n : Nat} (σ : Perm n) (x : Fin n) :
    iterate σ.symm (cycleLen σ x) x = x := by
  have h := (cycleLen_spec σ x).2.2.1
  have h2 := congrArg (iterate σ.symm (cycleLen σ x)) h
  rw [iterate_symm_cancel] at h2
  exact h2.symm

theorem iterate_symm_mod_cycleLen {n : Nat} (σ : Perm n) (x : Fin n) (k : Nat) :
    iterate σ.symm k x = iterate σ.symm (k % cycleLen σ x) x := by
  have hmul : ∀ q, iterate σ.symm (q * cycleLen σ x) x = x := by
    intro q
    induction q with
    | zero => simp [iterate]
    | succ q ih => rw [Nat.succ_mul, iterate_add, iterate_symm_cycleLen, ih]
  have hdiv : k = k % cycleLen σ x + (k / cycleLen σ x) * cycleLen σ x := by
    have := Nat.div_add_mod k (cycleLen σ x)
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [hdiv, iterate_add, hmul]

theorem iterate_eq_iff_mod {n : Nat} (σ : Perm n) (x : Fin n) (a b : Nat) :
    iterate σ a x = iterate σ b x ↔ a % cycleLen σ x = b % cycleLen σ x := by
  have hs := cycleLen_spec σ x
  have hpos : 0 < cycleLen σ x := by omega
  constructor
  · intro h
    rw [iterate_mod_cycleLen σ x a, iterate_mod_cycleLen σ x b] at h
    let ra := a % cycleLen σ x
    let rb := b % cycleLen σ x
    have hra : ra < cycleLen σ x := Nat.mod_lt a hpos
    have hrb : rb < cycleLen σ x := Nat.mod_lt b hpos
    by_cases hlt : ra < rb
    · exfalso
      have hsplit : rb = ra + (rb - ra) := by omega
      change iterate σ ra x = iterate σ rb x at h
      rw [hsplit, iterate_add] at h
      have hinv := congrArg (iterate σ.symm ra) h
      rw [iterate_symm_cancel, iterate_symm_cancel] at hinv
      exact hs.2.2.2 (rb - ra) (by omega) (by omega) hinv.symm
    · by_cases hgt : rb < ra
      · exfalso
        have hsplit : ra = rb + (ra - rb) := by omega
        change iterate σ ra x = iterate σ rb x at h
        rw [hsplit, iterate_add] at h
        have hinv := congrArg (iterate σ.symm rb) h
        rw [iterate_symm_cancel, iterate_symm_cancel] at hinv
        exact hs.2.2.2 (ra - rb) (by omega) (by omega) hinv
      · omega
  · intro h
    rw [iterate_mod_cycleLen σ x a, iterate_mod_cycleLen σ x b, h]

/-- Canonical orbit representative (minimum index in the cycle of `x`). -/
def orbitMinAux {n : Nat} (σ : Perm n) (x : Fin n) : Nat → Fin n → Fin n
  | 0, best => best
  | k + 1, best =>
    let cur := iterate σ k x
    let best' := if cur.val < best.val then cur else best
    orbitMinAux σ x k best'

def orbitRep {n : Nat} (σ : Perm n) (x : Fin n) : Fin n :=
  orbitMinAux σ x (cycleLen σ x) x

private theorem orbitMinAux_in_orbit {n : Nat} (σ : Perm n) (x : Fin n) :
    ∀ k best, (∃ t, iterate σ t x = best) →
      ∃ t, iterate σ t x = orbitMinAux σ x k best := by
  intro k
  induction k with
  | zero => intro best hb; exact hb
  | succ k ih =>
    intro best hb
    unfold orbitMinAux
    apply ih
    split
    · exact ⟨k, rfl⟩
    · exact hb

private theorem orbitMinAux_le {n : Nat} (σ : Perm n) (x : Fin n) :
    ∀ k best, (orbitMinAux σ x k best).val ≤ best.val ∧
      ∀ j, j < k → (orbitMinAux σ x k best).val ≤ (iterate σ j x).val := by
  intro k
  induction k with
  | zero => intro best; exact ⟨Nat.le_refl _, fun _ h => by omega⟩
  | succ k ih =>
    intro best
    unfold orbitMinAux
    dsimp only
    split
    · rename_i hlt
      have ⟨h1, h2⟩ := ih (iterate σ k x)
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact h1
      · exact h2 j (by omega)
    · rename_i hge
      have ⟨h1, h2⟩ := ih best
      refine ⟨h1, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; omega
      · exact h2 j (by omega)

theorem orbitRep_in_orbit {n : Nat} (σ : Perm n) (x : Fin n) :
    ∃ t, iterate σ t x = orbitRep σ x :=
  orbitMinAux_in_orbit σ x (cycleLen σ x) x ⟨0, rfl⟩

theorem orbitRep_le_iterate {n : Nat} (σ : Perm n) (x : Fin n) (t : Nat) :
    (orbitRep σ x).val ≤ (iterate σ t x).val := by
  rw [iterate_mod_cycleLen σ x t]
  have hs := cycleLen_spec σ x
  exact (orbitMinAux_le σ x (cycleLen σ x) x).2 _ (Nat.mod_lt t (by omega))

theorem orbitRep_apply {n : Nat} (σ : Perm n) (x : Fin n) :
    orbitRep σ (σ x) = orbitRep σ x := by
  apply Fin.ext
  have h1 : (orbitRep σ x).val ≤ (orbitRep σ (σ x)).val := by
    rcases orbitRep_in_orbit σ (σ x) with ⟨t, ht⟩
    rw [← ht, iterate_comm_apply]
    exact orbitRep_le_iterate σ x (t + 1)
  have h2 : (orbitRep σ (σ x)).val ≤ (orbitRep σ x).val := by
    rcases orbitRep_in_orbit σ x with ⟨t, ht⟩
    have hs := cycleLen_spec σ x
    have hstep : iterate σ (t + cycleLen σ x - 1) (σ x) = iterate σ t x := by
      rw [iterate_comm_apply]
      have : t + cycleLen σ x - 1 + 1 = t + cycleLen σ x := by omega
      change iterate σ (t + cycleLen σ x - 1 + 1) x = iterate σ t x
      rw [this, iterate_add, hs.2.2.1]
    rw [← ht, ← hstep]
    exact orbitRep_le_iterate σ (σ x) _
  omega

theorem orbitRep_iterate {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    orbitRep σ (iterate σ k x) = orbitRep σ x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, orbitRep_apply, ih]

theorem orbitRep_idem {n : Nat} (σ : Perm n) (x : Fin n) :
    orbitRep σ (orbitRep σ x) = orbitRep σ x := by
  rcases orbitRep_in_orbit σ x with ⟨t, ht⟩
  conv => lhs; rw [← ht]
  rw [orbitRep_iterate]

theorem cycleLen_orbitRep {n : Nat} (σ : Perm n) (x : Fin n) :
    cycleLen σ (orbitRep σ x) = cycleLen σ x := by
  rcases orbitRep_in_orbit σ x with ⟨t, ht⟩
  rw [← ht, cycleLen_iterate]

def orbitPosAux {n : Nat} (σ : Perm n) (rep target : Fin n) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    if iterate σ acc rep = target then acc else orbitPosAux σ rep target fuel (acc + 1)

def orbitPos {n : Nat} (σ : Perm n) (x : Fin n) : Nat :=
  orbitPosAux σ (orbitRep σ x) x (cycleLen σ x) 0

private theorem orbitPosAux_spec {n : Nat} (σ : Perm n) (rep target : Fin n) :
    ∀ fuel acc, (∃ k, acc ≤ k ∧ k ≤ acc + fuel ∧ iterate σ k rep = target) →
      let p := orbitPosAux σ rep target fuel acc
      acc ≤ p ∧ p ≤ acc + fuel ∧ iterate σ p rep = target := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc ⟨k, h1, h2, heq⟩
    have : k = acc := by omega
    subst this
    simp only [orbitPosAux]
    exact ⟨Nat.le_refl _, by omega, heq⟩
  | succ fuel ih =>
    intro acc hex
    unfold orbitPosAux
    split
    · rename_i heq; exact ⟨Nat.le_refl _, by omega, heq⟩
    · rename_i hne
      have hex' : ∃ k, acc + 1 ≤ k ∧ k ≤ (acc + 1) + fuel ∧ iterate σ k rep = target := by
        rcases hex with ⟨k, h1, h2, heq⟩
        have : k ≠ acc := fun h => hne (h ▸ heq)
        exact ⟨k, by omega, by omega, heq⟩
      have h := ih (acc + 1) hex'
      exact ⟨by omega, by omega, h.2.2⟩

theorem orbitPos_spec {n : Nat} (σ : Perm n) (x : Fin n) :
    orbitPos σ x < cycleLen σ x ∧ iterate σ (orbitPos σ x) (orbitRep σ x) = x := by
  rcases orbitRep_in_orbit σ x with ⟨t, ht⟩
  have hs := cycleLen_spec σ x
  have hcl := cycleLen_orbitRep σ x
  have hpos : 0 < cycleLen σ x := by omega
  let L := cycleLen σ x
  let d := (L - t % L) % L
  have hd_lt : d < L := Nat.mod_lt _ hpos
  have hd_eq : iterate σ d (orbitRep σ x) = x := by
    rw [← ht, ← iterate_add, iterate_mod_cycleLen σ x (d + t)]
    have hmod : (d + t) % L = 0 := by
      have htlt : t % L < L := Nat.mod_lt t hpos
      have h1 : (d + t) % L = (d % L + t % L) % L := Nat.add_mod d t L
      have hdm : d % L = (L - t % L) % L := Nat.mod_mod _ _
      have h2 : ((L - t % L) % L + t % L) % L = (L - t % L + t % L) % L := by
        rw [Nat.add_mod (L - t % L) (t % L) L]
        simp
      have h3 : L - t % L + t % L = L := by omega
      rw [h1, hdm, h2, h3, Nat.mod_self]
    rw [hmod]; rfl
  have hres := orbitPosAux_spec σ (orbitRep σ x) x L 0 ⟨d, by omega, by omega, hd_eq⟩
  have hle : orbitPos σ x ≤ L := by simpa [orbitPos, L] using hres.2.1
  have heq_op : iterate σ (orbitPos σ x) (orbitRep σ x) = x := hres.2.2
  refine ⟨?_, heq_op⟩
  by_cases hlt : orbitPos σ x < L
  · exact hlt
  · have heqL : orbitPos σ x = L := by omega
    have h0 : iterate σ 0 (orbitRep σ x) = x := by
      rw [heqL] at heq_op
      change iterate σ (cycleLen σ x) (orbitRep σ x) = x at heq_op
      rw [← hcl, (cycleLen_spec σ (orbitRep σ x)).2.2.1] at heq_op
      exact heq_op
    have hstop : orbitPos σ x = 0 := by
      unfold orbitPos
      cases hL : cycleLen σ x with
      | zero => omega
      | succ L' => unfold orbitPosAux; simp [h0]
    omega

/-- Conjugacy in `S_n`. -/
def Conjugate {n : Nat} (σ τ : Perm n) : Prop :=
  ∃ γ : Perm n, ∀ x, τ (γ x) = γ (σ x)

theorem conjugate_refl {n : Nat} (σ : Perm n) : Conjugate σ σ :=
  ⟨Perm.id n, fun _ => rfl⟩

theorem conjugate_symm_rel {n : Nat} {σ τ : Perm n} (h : Conjugate σ τ) : Conjugate τ σ := by
  rcases h with ⟨γ, hγ⟩
  refine ⟨γ.symm, fun x => ?_⟩
  have := hγ (γ.symm x)
  rw [apply_symm] at this
  have h2 := congrArg γ.symm this
  simpa [symm_apply] using h2.symm

theorem conjugate_trans {n : Nat} {σ τ ρ : Perm n}
    (h1 : Conjugate σ τ) (h2 : Conjugate τ ρ) : Conjugate σ ρ := by
  rcases h1 with ⟨γ1, hγ1⟩
  rcases h2 with ⟨γ2, hγ2⟩
  exact ⟨Perm.comp γ2 γ1, fun x => by simp [Perm.comp, hγ2, hγ1]⟩

theorem conjugate_revComp {n : Nat} (σ : Perm n) : Conjugate σ σ.revComp :=
  ⟨rev n, fun x => by simp [revComp, comp, rev_rev]⟩

/-- Every permutation `σ` is conjugate to its inverse `σ⁻¹`. -/
theorem conjugate_symm {n : Nat} (σ : Perm n) : Conjugate σ σ.symm := by
  let γfun : Fin n → Fin n := fun x =>
    iterate σ.symm (orbitPos σ x) (orbitRep σ x)
  have h_as_pos : ∀ x, γfun x = iterate σ ((cycleLen σ x - orbitPos σ x) % cycleLen σ x) (orbitRep σ x) := by
    intro x
    have hps := orbitPos_spec σ x
    let rep := orbitRep σ x
    let L := cycleLen σ x
    have hcl_rep : cycleLen σ rep = L := cycleLen_orbitRep σ x
    have h1 : iterate σ (orbitPos σ x) (γfun x) = rep := iterate_symm_cancel_right σ _ _
    have h2 : iterate σ (orbitPos σ x) (iterate σ ((L - orbitPos σ x) % L) rep) = rep := by
      rw [← iterate_add, iterate_mod_cycleLen σ rep, hcl_rep]
      have hmod : (orbitPos σ x + (L - orbitPos σ x) % L) % L = 0 := by
        have : orbitPos σ x < L := hps.1
        calc (orbitPos σ x + (L - orbitPos σ x) % L) % L
            = (orbitPos σ x + (L - orbitPos σ x)) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = L % L := by congr 1; omega
          _ = 0 := Nat.mod_self L
      rw [hmod]; rfl
    have h3 := congrArg (iterate σ.symm (orbitPos σ x)) (h1.trans h2.symm)
    simpa [iterate_symm_cancel] using h3
  have h_inv : ∀ x, γfun (γfun x) = x := by
    intro x
    have hps := orbitPos_spec σ x
    let rep := orbitRep σ x
    let L := cycleLen σ x
    have hLpos : 0 < L := by have := (cycleLen_spec σ x).1; omega
    have hcl_rep : cycleLen σ rep = L := cycleLen_orbitRep σ x
    have hγ := h_as_pos x
    have hrep_eq : orbitRep σ (γfun x) = rep := by
      rw [hγ, orbitRep_iterate, orbitRep_idem]
    have hcl_eq : cycleLen σ (γfun x) = L := by
      rw [hγ, cycleLen_iterate, hcl_rep]
    have hpos_eq : orbitPos σ (γfun x) = (L - orbitPos σ x) % L := by
      have hps2 := orbitPos_spec σ (γfun x)
      rw [hrep_eq, hcl_eq] at hps2
      have hmod := (iterate_eq_iff_mod σ rep (orbitPos σ (γfun x)) ((L - orbitPos σ x) % L)).mp
        (hps2.2.trans hγ)
      rw [hcl_rep, Nat.mod_eq_of_lt hps2.1, Nat.mod_mod] at hmod
      exact hmod
    show iterate σ.symm (orbitPos σ (γfun x)) (orbitRep σ (γfun x)) = x
    rw [hrep_eq, hpos_eq]
    -- Apply `iterate σ ((L - orbitPos σ x) % L)` to both sides and compare with `rep`
    let q := (L - orbitPos σ x) % L
    have hL : iterate σ q (iterate σ.symm q rep) = rep := iterate_symm_cancel_right σ q rep
    have hR : iterate σ q x = rep := by
      rw [← hps.2, ← iterate_add, iterate_mod_cycleLen σ rep, hcl_rep]
      have hmod : (q + orbitPos σ x) % L = 0 := by
        have : orbitPos σ x < L := hps.1
        calc (q + orbitPos σ x) % L
            = ((L - orbitPos σ x) + orbitPos σ x) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = L % L := by congr 1; omega
          _ = 0 := Nat.mod_self L
      rw [hmod]; rfl
    have hcancel := congrArg (iterate σ.symm q) (hL.trans hR.symm)
    simpa [iterate_symm_cancel] using hcancel
  refine ⟨⟨γfun, γfun, h_inv, h_inv⟩, fun x => ?_⟩
  change σ.symm (γfun x) = γfun (σ x)
  have hps := orbitPos_spec σ x
  have hLpos : 0 < cycleLen σ x := by have := (cycleLen_spec σ x).1; omega
  have hcl_rep := cycleLen_orbitRep σ x
  have hrep_sx : orbitRep σ (σ x) = orbitRep σ x := orbitRep_apply σ x
  have hcl_sx : cycleLen σ (σ x) = cycleLen σ x := cycleLen_apply σ x
  have hpos_sx : orbitPos σ (σ x) = (orbitPos σ x + 1) % cycleLen σ x := by
    have hps2 := orbitPos_spec σ (σ x)
    rw [hrep_sx, hcl_sx] at hps2
    have hstep : iterate σ (orbitPos σ x + 1) (orbitRep σ x) = σ x := by
      simp [iterate, hps.2]
    have hmod := (iterate_eq_iff_mod σ (orbitRep σ x) (orbitPos σ (σ x)) (orbitPos σ x + 1)).mp
      (hps2.2.trans hstep.symm)
    rw [hcl_rep, Nat.mod_eq_of_lt hps2.1] at hmod
    exact hmod
  show σ.symm (iterate σ.symm (orbitPos σ x) (orbitRep σ x)) =
       iterate σ.symm (orbitPos σ (σ x)) (orbitRep σ (σ x))
  rw [hrep_sx, hpos_sx]
  change iterate σ.symm (orbitPos σ x + 1) (orbitRep σ x) =
         iterate σ.symm ((orbitPos σ x + 1) % cycleLen σ x) (orbitRep σ x)
  rw [iterate_symm_mod_cycleLen σ (orbitRep σ x) (orbitPos σ x + 1), hcl_rep]

/-! ### Cycle Type and Cycle Count Invariance from Conjugacy -/

theorem conjugate_iterate {n : Nat} {σ τ γ : Perm n} (hγ : ∀ x, τ (γ x) = γ (σ x))
    (k : Nat) (x : Fin n) : iterate τ k (γ x) = γ (iterate σ k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, ih, hγ]

theorem conjugate_cycleLen {n : Nat} {σ τ γ : Perm n} (hγ : ∀ x, τ (γ x) = γ (σ x))
    (x : Fin n) : cycleLen τ (γ x) = cycleLen σ x := by
  have hs := cycleLen_spec σ x
  apply cycleLen_eq_of_spec hs.1
  · rw [conjugate_iterate hγ, hs.2.2.1]
  · intro j hj1 hj2 heq
    rw [conjugate_iterate hγ] at heq
    exact hs.2.2.2 j hj1 hj2 (γ.injective heq)

/-- Helper: counting elements of `Fin n` satisfying a boolean predicate is invariant under bijection. -/
def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

theorem finCount_eq_of_bij {n : Nat} (p q : Fin n → Bool)
    (f : Fin n → Fin n) (g : Fin n → Fin n)
    (hfg : ∀ x, p x = true → q (f x) = true ∧ g (f x) = x)
    (hgf : ∀ y, q y = true → p (g y) = true ∧ f (g y) = y) :
    finCount p = finCount q := by
  -- Prove by comparing `filter p (finRange n)` and `filter q (finRange n)` via `Nodup` list length!
  let L1 := (List.finRange n).filter p
  let L2 := (List.finRange n).filter q
  have hnd1 : L1.Nodup := (List.nodup_finRange n).filter p
  have hnd2 : L2.Nodup := (List.nodup_finRange n).filter q
  have hlen_le : ∀ {α : Type} [DecidableEq α] (A B : List α) (h : α → α),
      A.Nodup → (∀ a ∈ A, h a ∈ B) → (∀ a1 ∈ A, ∀ a2 ∈ A, h a1 = h a2 → a1 = a2) →
      A.length ≤ B.length := by
    intro α _ A B h hA hsub hinj
    -- Prove that `(A.map h).Nodup` and every element is in `B`, then sub-list length bound!
    have hmap_nd : (A.map h).Nodup := by
      induction A with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.nodup_cons] at hA
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hA.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨x, hx, hxe⟩
        have := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) hxe
        subst this
        exact hA.1 hx
    have hmap_sub : ∀ x ∈ A.map h, x ∈ B := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact hsub a ha
    have hle : ∀ (X Y : List α), X.Nodup → (∀ x ∈ X, x ∈ Y) → X.length ≤ Y.length := by
      intro X
      induction X with
      | nil => intro Y _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro Y hnd hsubY
        rw [List.nodup_cons] at hnd
        have hxY : x ∈ Y := hsubY x (List.mem_cons_self ..)
        let Y' := Y.erase x
        have hlenY : Y'.length + 1 = Y.length := by
          have h1 : Y'.length = Y.length - 1 := List.length_erase_of_mem hxY
          have hpos : 0 < Y.length := List.length_pos_of_mem hxY
          omega
        have hsub' : ∀ z ∈ xs, z ∈ Y' := by
          intro z hz
          have hzx : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
          exact (List.mem_erase_of_ne hzx).mpr (hsubY z (List.mem_cons_of_mem _ hz))
        have ih_res := ih Y' hnd.2 hsub'
        simp only [List.length_cons]
        omega
    have := hle (A.map h) B hmap_nd hmap_sub
    simpa [List.length_map] using this
  have h12 : L1.length ≤ L2.length := by
    apply hlen_le L1 L2 f hnd1
    · intro a ha
      rw [List.mem_filter] at ha
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, (hfg a ha.2).1⟩
    · intro a1 ha1 a2 ha2 hfeq
      rw [List.mem_filter] at ha1 ha2
      have := congrArg g hfeq
      rw [(hfg a1 ha1.2).2, (hfg a2 ha2.2).2] at this
      exact this
  have h21 : L2.length ≤ L1.length := by
    apply hlen_le L2 L1 g hnd2
    · intro b hb
      rw [List.mem_filter] at hb
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, (hgf b hb.2).1⟩
    · intro b1 hb1 b2 hb2 hgeq
      rw [List.mem_filter] at hb1 hb2
      have := congrArg f hgeq
      rw [(hgf b1 hb1.2).2, (hgf b2 hb2.2).2] at this
      exact this
  simp only [finCount, List.countP_eq_length_filter]
  exact Nat.le_antisymm h12 h21

/-- Two permutations have the same cycle type iff for every `k`, they have the same number
    of elements belonging to a cycle of length `k` (equivalently, the same multiset of cycle lengths). -/
def SameCycleType {n : Nat} (σ τ : Perm n) : Prop :=
  ∀ k : Nat, finCount (fun x => decide (cycleLen σ x = k)) =
             finCount (fun x => decide (cycleLen τ x = k))

/-- The number of cycles of `σ`, equal to the number of canonical orbit representatives. -/
def cycleCount {n : Nat} (σ : Perm n) : Nat :=
  finCount (fun x => decide (orbitRep σ x = x))

/-- Reflection length `ℓ'(σ) = n - c(σ)`. -/
def reflLen {n : Nat} (σ : Perm n) : Nat :=
  n - cycleCount σ

theorem conjugate_sameCycleType {n : Nat} {σ τ : Perm n} (h : Conjugate σ τ) :
    SameCycleType σ τ := by
  rcases h with ⟨γ, hγ⟩
  intro k
  apply finCount_eq_of_bij _ _ γ γ.symm
  · intro x hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact ⟨by rw [conjugate_cycleLen hγ, hx], symm_apply γ x⟩
  · intro y hy
    simp only [decide_eq_true_eq] at hy ⊢
    refine ⟨?_, apply_symm γ y⟩
    have := conjugate_cycleLen hγ (γ.symm y)
    rw [apply_symm] at this
    exact this.symm.trans hy

theorem conjugate_cycleCount {n : Nat} {σ τ : Perm n} (h : Conjugate σ τ) :
    cycleCount σ = cycleCount τ := by
  rcases h with ⟨γ, hγ⟩
  have hγ_inv : ∀ y, σ (γ.symm y) = γ.symm (τ y) := by
    intro y
    have := hγ (γ.symm y)
    rw [apply_symm] at this
    have h2 := congrArg γ.symm this
    simpa [symm_apply] using h2.symm
  apply finCount_eq_of_bij _ _ (fun x => orbitRep τ (γ x)) (fun y => orbitRep σ (γ.symm y))
  · intro x hx
    simp only [decide_eq_true_eq] at hx ⊢
    refine ⟨orbitRep_idem τ (γ x), ?_⟩
    rcases orbitRep_in_orbit τ (γ x) with ⟨t, ht⟩
    rw [← ht, conjugate_iterate hγ, symm_apply, orbitRep_iterate, hx]
  · intro y hy
    simp only [decide_eq_true_eq] at hy ⊢
    refine ⟨orbitRep_idem σ (γ.symm y), ?_⟩
    rcases orbitRep_in_orbit σ (γ.symm y) with ⟨t, ht⟩
    rw [← ht, conjugate_iterate hγ_inv, apply_symm, orbitRep_iterate, hy]

theorem conjugate_reflLen {n : Nat} {σ τ : Perm n} (h : Conjugate σ τ) :
    reflLen σ = reflLen τ := by
  simp [reflLen, conjugate_cycleCount h]

/-! ### Pattern Avoidance and Inversion Graphs -/

def Avoids3421 {n : Nat} (σ : Perm n) : Prop :=
  ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ d < σ c ∧ σ c < σ a ∧ σ a < σ b

def Avoids4312 {n : Nat} (σ : Perm n) : Prop :=
  ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ b ∧ σ b < σ a

def Avoids231 {n : Nat} (σ : Perm n) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ σ c < σ a ∧ σ a < σ b

def Avoids312 {n : Nat} (σ : Perm n) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ σ b < σ c ∧ σ c < σ a

def InClass {n : Nat} (σ : Perm n) : Prop :=
  Avoids3421 σ ∧ Avoids4312 σ

theorem avoids3421_symm {n : Nat} {σ : Perm n} (h : Avoids4312 σ) : Avoids3421 σ.symm := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  apply h
  refine ⟨σ.symm d, σ.symm c, σ.symm a, σ.symm b, h1, h2, h3, ?_, ?_, ?_⟩ <;>
    simpa [Perm.symm, σ.right_inv]

theorem avoids4312_symm {n : Nat} {σ : Perm n} (h : Avoids3421 σ) : Avoids4312 σ.symm := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  apply h
  refine ⟨σ.symm c, σ.symm d, σ.symm b, σ.symm a, h1, h2, h3, ?_, ?_, ?_⟩ <;>
    simpa [Perm.symm, σ.right_inv]

theorem inClass_symm {n : Nat} {σ : Perm n} (h : InClass σ) : InClass σ.symm :=
  ⟨avoids3421_symm h.2, avoids4312_symm h.1⟩

theorem avoids3421_revComp {n : Nat} {σ : Perm n} (h : Avoids4312 σ) : Avoids3421 σ.revComp := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  apply h
  refine ⟨rev n d, rev n c, rev n b, rev n a,
    (rev_lt_iff _ _).mpr hcd, (rev_lt_iff _ _).mpr hbc, (rev_lt_iff _ _).mpr hab, ?_, ?_, ?_⟩
  · exact (rev_lt_iff _ _).mp h3
  · exact (rev_lt_iff _ _).mp h2
  · exact (rev_lt_iff _ _).mp h1

theorem avoids4312_revComp {n : Nat} {σ : Perm n} (h : Avoids3421 σ) : Avoids4312 σ.revComp := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  apply h
  refine ⟨rev n d, rev n c, rev n b, rev n a,
    (rev_lt_iff _ _).mpr hcd, (rev_lt_iff _ _).mpr hbc, (rev_lt_iff _ _).mpr hab, ?_, ?_, ?_⟩
  · exact (rev_lt_iff _ _).mp h3
  · exact (rev_lt_iff _ _).mp h2
  · exact (rev_lt_iff _ _).mp h1

theorem inClass_revComp {n : Nat} {σ : Perm n} (h : InClass σ) : InClass σ.revComp :=
  ⟨avoids3421_revComp h.2, avoids4312_revComp h.1⟩

theorem avoids231_revComp {n : Nat} {σ : Perm n} (h : Avoids312 σ) : Avoids231 σ.revComp := by
  rintro ⟨a, b, c, hab, hbc, h1, h2⟩
  apply h
  refine ⟨rev n c, rev n b, rev n a, (rev_lt_iff _ _).mpr hbc, (rev_lt_iff _ _).mpr hab,
    (rev_lt_iff _ _).mp h2, (rev_lt_iff _ _).mp h1⟩

theorem avoids312_revComp {n : Nat} {σ : Perm n} (h : Avoids231 σ) : Avoids312 σ.revComp := by
  rintro ⟨a, b, c, hab, hbc, h1, h2⟩
  apply h
  refine ⟨rev n c, rev n b, rev n a, (rev_lt_iff _ _).mpr hbc, (rev_lt_iff _ _).mpr hab,
    (rev_lt_iff _ _).mp h2, (rev_lt_iff _ _).mp h1⟩

/-- Position-labeled inversion adjacency. -/
def invAdj {n : Nat} (σ : Perm n) (i j : Fin n) : Bool :=
  decide ((i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j))

/-- Value-labeled inversion adjacency (the convention of Mandrick–Tenner–Vatter). -/
def valInvAdj {n : Nat} (σ : Perm n) (a b : Fin n) : Bool :=
  decide ((σ.symm a < σ.symm b ∧ b < a) ∨ (σ.symm b < σ.symm a ∧ a < b))

def GraphIso {n : Nat} (σ τ : Perm n) : Prop :=
  ∃ φ : Perm n, ∀ i j, invAdj σ i j = invAdj τ (φ i) (φ j)

def ValGraphIso {n : Nat} (σ τ : Perm n) : Prop :=
  ∃ φ : Perm n, ∀ a b, valInvAdj σ a b = valInvAdj τ (φ a) (φ b)

theorem invAdj_eq_valInvAdj {n : Nat} (σ : Perm n) (i j : Fin n) :
    invAdj σ i j = valInvAdj σ (σ i) (σ j) := by
  simp only [invAdj, valInvAdj, Perm.symm, σ.left_inv]

theorem valGraphIso_iff_graphIso {n : Nat} (σ τ : Perm n) :
    ValGraphIso σ τ ↔ GraphIso σ τ := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨Perm.comp τ.symm (Perm.comp φ σ), fun i j => ?_⟩
    rw [invAdj_eq_valInvAdj σ i j, hφ (σ i) (σ j), invAdj_eq_valInvAdj τ]
    simp [Perm.comp, Perm.symm, τ.right_inv]
  · rintro ⟨φ, hφ⟩
    refine ⟨Perm.comp τ (Perm.comp φ σ.symm), fun a b => ?_⟩
    have h1 := invAdj_eq_valInvAdj σ (σ.symm a) (σ.symm b)
    have h2 := invAdj_eq_valInvAdj τ (φ (σ.symm a)) (φ (σ.symm b))
    rw [apply_symm, apply_symm] at h1
    rw [← h1, hφ (σ.symm a) (σ.symm b), h2]
    rfl

theorem graphIso_refl {n : Nat} (σ : Perm n) : GraphIso σ σ :=
  ⟨Perm.id n, fun _ _ => rfl⟩

theorem graphIso_symm_rel {n : Nat} {σ τ : Perm n} (h : GraphIso σ τ) : GraphIso τ σ := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, fun i j => ?_⟩
  have := hφ (φ.symm i) (φ.symm j)
  simpa [Perm.symm, φ.right_inv] using this.symm

theorem graphIso_trans {n : Nat} {σ τ ρ : Perm n}
    (h1 : GraphIso σ τ) (h2 : GraphIso τ ρ) : GraphIso σ ρ := by
  rcases h1 with ⟨φ1, hφ1⟩
  rcases h2 with ⟨φ2, hφ2⟩
  exact ⟨Perm.comp φ2 φ1, fun i j => by simp [Perm.comp, hφ1, hφ2]⟩

theorem graphIso_symm_perm {n : Nat} (σ : Perm n) : GraphIso σ σ.symm := by
  refine ⟨σ, fun i j => ?_⟩
  simp only [invAdj, Perm.symm, σ.left_inv]
  by_cases h : (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j)
  · have h' : (σ i < σ j ∧ j < i) ∨ (σ j < σ i ∧ i < j) := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact Or.inl ⟨b, a⟩
    simp [h, h']
  · have h' : ¬((σ i < σ j ∧ j < i) ∨ (σ j < σ i ∧ i < j)) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact h (Or.inr ⟨b, a⟩)
      · exact h (Or.inl ⟨b, a⟩)
    simp [h, h']

theorem graphIso_revComp {n : Nat} (σ : Perm n) : GraphIso σ σ.revComp := by
  refine ⟨rev n, fun i j => ?_⟩
  simp only [invAdj, revComp_apply, rev_rev, rev_lt_iff]
  by_cases h : (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j)
  · have h' : (j < i ∧ σ i < σ j) ∨ (i < j ∧ σ j < σ i) := Or.symm h
    simp [h, h']
  · have h' : ¬((j < i ∧ σ i < σ j) ∨ (i < j ∧ σ j < σ i)) := fun hc => h (Or.symm hc)
    simp [h, h']

end Perm

end MTV
