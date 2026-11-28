import MandrickTennerVatter.PrimeDecomposition

/-!
# MainTheorem: Resolution of Mandrick–Tenner–Vatter Conjectures 8.3 & 8.5 (`arXiv:2611.33575`)

We prove the full strong theorem:
* **`av3421_4312_graphIso_conjugate`**: For all `n ≥ 0` and `σ, τ ∈ Av(3421, 4312)` of length `n`,
  if their inversion graphs are isomorphic (`G_σ ≅ G_τ`), then `σ` and `τ` are **conjugate in `S_n`**.

Immediate corollaries resolving the open conjectures of Sean Mandrick, Bridget Eileen Tenner,
and Vincent Vatter (*"Reflections in graphs"*, `arXiv:2611.33575`, Nov 25, 2026):
* **`mandrick_tenner_vatter_conjecture_8_5`** (Conjecture 8.5 / `conj:cycle-type-invariant`):
  Cycle type is an inversion-graph invariant for `Av(3421, 4312)`.
* **`mandrick_tenner_vatter_conjecture_8_3`** (Conjecture 8.3 / `conj:reflection-length-invariant`):
  Cycle count `c(σ)` and reflection length `ℓ'(σ) = n - c(σ)` are graph invariants for `Av(3421, 4312)`.
* **`av3421_4312_maximal`** (Maximality for Questions 8.2 & 8.4):
  `4231 ∈ Av(3421, 4312)` shares the diamond inversion graph `K_4 - e` with both `3421` and `4312`,
  yet `c(4231) = 3 ≠ 1 = c(3421) = c(4312)`, proving that `Av(3421, 4312)` is maximal with respect to
  cycle-count and cycle-type graph invariance.
-/

namespace MTV

namespace Perm

/-- **Main Conjugacy Theorem**:
    For any `n : Nat` and any `σ, τ ∈ Av(3421, 4312)` of length `n`,
    isomorphic inversion graphs imply conjugacy in `S_n`. -/
theorem av3421_4312_graphIso_conjugate :
    ∀ {n : Nat} {σ τ : Perm n}, InClass σ → InClass τ → GraphIso σ τ → Conjugate σ τ := by
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ {σ τ : Perm n}, InClass σ → InClass τ → GraphIso σ τ → Conjugate σ τ) n ?_
  intro n ih σ τ hσ hτ hiso
  by_cases hn : n ≤ 1
  · -- Base case `n ≤ 1`: every two permutations of `Fin n` are equal!
    have hfun : ∀ x : Fin n, σ x = τ x := fun x => by
      apply Fin.ext; have := (σ x).isLt; have := (τ x).isLt; omega
    have heq : σ = τ := by
      cases σ with | mk f1 g1 l1 r1 =>
      cases τ with | mk f2 g2 l2 r2 =>
      have hfeq : f1 = f2 := funext hfun
      subst hfeq
      have hgeq : g1 = g2 := funext fun y => by
        have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
      subst hgeq; rfl
    rw [heq]; exact conjugate_refl τ
  · -- Inductive step `n ≥ 2`: modular decomposition trichotomy (Cases 1, 2, 3)!
    by_cases hconn : Graph.IsConnected (Graph.invGraph σ)
    · by_cases hcconn : Graph.IsConnected (Graph.invGraph σ).compl
      · exact case3_primeQuotient (by omega) hσ hτ hiso hconn hcconn
          (fun m hm A B hA hB hAB => ih m hm hA hB hAB)
      · exact case2_coDisconnected hσ hτ hiso hcconn
          (fun m hm A B hA hB hAB => ih m hm hA hB hAB)
    · exact case1_disconnected hσ hτ hiso hconn
        (fun m hm A B hA hB hAB => ih m hm hA hB hAB)

/-- **Mandrick–Tenner–Vatter Conjecture 8.5** (`arXiv:2611.33575`, `conj:cycle-type-invariant`):
    Cycle type is a graph invariant for `Av(3421, 4312)` (value-labeled inversion graph). -/
theorem mandrick_tenner_vatter_conjecture_8_5 {n : Nat} {σ τ : Perm n}
    (hσ : InClass σ) (hτ : InClass τ) (hiso : ValGraphIso σ τ) :
    SameCycleType σ τ :=
  conjugate_sameCycleType
    (av3421_4312_graphIso_conjugate hσ hτ ((valGraphIso_iff_graphIso σ τ).mp hiso))

/-- **Mandrick–Tenner–Vatter Conjecture 8.5** (position-labeled inversion graph form). -/
theorem mandrick_tenner_vatter_conjecture_8_5_pos {n : Nat} {σ τ : Perm n}
    (hσ : InClass σ) (hτ : InClass τ) (hiso : GraphIso σ τ) :
    SameCycleType σ τ :=
  conjugate_sameCycleType (av3421_4312_graphIso_conjugate hσ hτ hiso)

/-- **Mandrick–Tenner–Vatter Conjecture 8.3** (`arXiv:2611.33575`, `conj:reflection-length-invariant`):
    Both the number of cycles `c(σ)` and the reflection length `ℓ'(σ) = n - c(σ)` are
    inversion-graph invariants for `Av(3421, 4312)`. -/
theorem mandrick_tenner_vatter_conjecture_8_3 {n : Nat} {σ τ : Perm n}
    (hσ : InClass σ) (hτ : InClass τ) (hiso : ValGraphIso σ τ) :
    cycleCount σ = cycleCount τ ∧ reflLen σ = reflLen τ := by
  have hconj := av3421_4312_graphIso_conjugate hσ hτ ((valGraphIso_iff_graphIso σ τ).mp hiso)
  exact ⟨conjugate_cycleCount hconj, conjugate_reflLen hconj⟩

/-! ### Bonus Corollary: Maximality of `Av(3421, 4312)` (Questions 8.2 & 8.4) -/

/-- Explicit permutation `4231 ∈ S_4` (0-indexed: `0↦3, 1↦1, 2↦2, 3↦0`). -/
def perm4231 : Perm 4 where
  toFun := fun i => match i.val with | 0 => ⟨3, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩
  invFun := fun i => match i.val with | 0 => ⟨3, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩
  left_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Explicit permutation `3421 ∈ S_4` (0-indexed: `0↦2, 1↦3, 2↦1, 3↦0`). -/
def perm3421 : Perm 4 where
  toFun := fun i => match i.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
  invFun := fun i => match i.val with | 0 => ⟨3, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩
  left_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Explicit permutation `4312 ∈ S_4` (0-indexed: `0↦3, 1↦2, 2↦0, 3↦1`). -/
def perm4312 : Perm 4 where
  toFun := fun i => match i.val with | 0 => ⟨3, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩
  invFun := fun i => match i.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
  left_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Involution `(0 2)` on `Fin 4` witnessing `G_{4231} ≅ G_{3421}`. -/
def swap02 : Perm 4 where
  toFun := fun i => match i.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨0, by omega⟩ | _ => ⟨3, by omega⟩
  invFun := fun i => match i.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨0, by omega⟩ | _ => ⟨3, by omega⟩
  left_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Involution `(1 3)` on `Fin 4` witnessing `G_{4231} ≅ G_{4312}`. -/
def swap13 : Perm 4 where
  toFun := fun i => match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩
  invFun := fun i => match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩
  left_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := by intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- **Maximality of `Av(3421, 4312)`**:
    `4231 ∈ Av(3421, 4312)` has the exact same diamond inversion graph `K_4 - e` as both `3421`
    and `4312`, yet `cycleCount 4231 = 3` while `cycleCount 3421 = cycleCount 4312 = 1`
    (so neither `3421` nor `4312` can be added to the class without breaking cycle-count
    and cycle-type graph invariance). -/
theorem av3421_4312_maximal :
    InClass perm4231 ∧
    ¬ Avoids3421 perm3421 ∧
    ¬ Avoids4312 perm4312 ∧
    ValGraphIso perm4231 perm3421 ∧
    ValGraphIso perm4231 perm4312 ∧
    cycleCount perm4231 = 3 ∧
    cycleCount perm3421 = 1 ∧
    cycleCount perm4312 = 1 ∧
    ¬ SameCycleType perm4231 perm3421 ∧
    ¬ SameCycleType perm4231 perm4312 := by
  have h4231_cls : InClass perm4231 := by
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd, h1, h2, h3⟩
      simp only [Fin.lt_def] at hab hbc hcd
      have ha0 : a = 0 := by omega
      have hb1 : b = 1 := by omega
      have hc2 : c = 2 := by omega
      have hd3 : d = 3 := by omega
      subst ha0; subst hb1; subst hc2; subst hd3
      simp [perm4231, Fin.lt_def] at h1 h2 h3
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd, h1, h2, h3⟩
      simp only [Fin.lt_def] at hab hbc hcd
      have ha0 : a = 0 := by omega
      have hb1 : b = 1 := by omega
      have hc2 : c = 2 := by omega
      have hd3 : d = 3 := by omega
      subst ha0; subst hb1; subst hc2; subst hd3
      simp [perm4231, Fin.lt_def] at h1 h2 h3
  have h3421_not : ¬ Avoids3421 perm3421 := fun h =>
    h ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h4312_not : ¬ Avoids4312 perm4312 := fun h =>
    h ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hiso1 : ValGraphIso perm4231 perm3421 := by
    rw [valGraphIso_iff_graphIso]
    refine ⟨swap02, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  have hiso2 : ValGraphIso perm4231 perm4312 := by
    rw [valGraphIso_iff_graphIso]
    refine ⟨swap13, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  have hc4231 : cycleCount perm4231 = 3 := by decide
  have hc3421 : cycleCount perm3421 = 1 := by decide
  have hc4312 : cycleCount perm4312 = 1 := by decide
  have hns1 : ¬ SameCycleType perm4231 perm3421 := by
    intro h
    have h1 := h 1
    have hv1 : finCount (fun x => decide (cycleLen perm4231 x = 1)) = 2 := by decide
    have hv2 : finCount (fun x => decide (cycleLen perm3421 x = 1)) = 0 := by decide
    omega
  have hns2 : ¬ SameCycleType perm4231 perm4312 := by
    intro h
    have h1 := h 1
    have hv1 : finCount (fun x => decide (cycleLen perm4231 x = 1)) = 2 := by decide
    have hv2 : finCount (fun x => decide (cycleLen perm4312 x = 1)) = 0 := by decide
    omega
  exact ⟨h4231_cls, h3421_not, h4312_not, hiso1, hiso2, hc4231, hc3421, hc4312, hns1, hns2⟩

/-- Classical pattern containment via an increasing choice of positions that preserves value order. -/
def IsPatternOf {m n : Nat} (pattern : Perm m) (σ : Perm n) : Prop :=
  ∃ f : Fin m → Fin n,
    (∀ i j, i < j → f i < f j) ∧
    (∀ i j, pattern i < pattern j → σ (f i) < σ (f j))

private def selectFour {n : Nat} (a b c d : Fin n) (i : Fin 4) : Fin n :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem finFour_cases (i : Fin 4) :
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
  have := i.isLt
  omega

private theorem selectFour_increasing {n : Nat} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∀ i j, i < j → selectFour a b c d i < selectFour a b c d j := by
  intro i j hij
  rcases finFour_cases i with hi | hi | hi | hi <;>
    rcases finFour_cases j with hj | hj | hj | hj <;>
    simp [selectFour, hi, hj, Fin.lt_def] at * <;> omega

private theorem observes3421 {n : Nat} {σ : Perm n} (h : ¬ Avoids3421 σ) :
    IsPatternOf perm3421 σ := by
  classical
  have hw : ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      σ d < σ c ∧ σ c < σ a ∧ σ a < σ b := Classical.byContradiction h
  rcases hw with ⟨a, b, c, d, hab, hbc, hcd, hdc, hca, hab'⟩
  refine ⟨selectFour a b c d, selectFour_increasing hab hbc hcd, ?_⟩
  intro i j hij
  rcases finFour_cases i with hi | hi | hi | hi <;>
    rcases finFour_cases j with hj | hj | hj | hj <;>
    simp [selectFour, perm3421, hi, hj, Fin.lt_def] at * <;> omega

private theorem observes4312 {n : Nat} {σ : Perm n} (h : ¬ Avoids4312 σ) :
    IsPatternOf perm4312 σ := by
  classical
  have hw : ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      σ c < σ d ∧ σ d < σ b ∧ σ b < σ a := Classical.byContradiction h
  rcases hw with ⟨a, b, c, d, hab, hbc, hcd, hcd', hdb, hba⟩
  refine ⟨selectFour a b c d, selectFour_increasing hab hbc hcd, ?_⟩
  intro i j hij
  rcases finFour_cases i with hi | hi | hi | hi <;>
    rcases finFour_cases j with hj | hj | hj | hj <;>
    simp [selectFour, perm4312, hi, hj, Fin.lt_def] at * <;> omega

/-- Any pattern-closed extension of the avoidance class with either invariance property
    is contained in the avoidance class. -/
theorem av3421_4312_inclusion_maximal (C : ∀ n, Perm n → Prop)
    (closed : ∀ {m n} {pattern : Perm m} {σ : Perm n},
      C n σ → IsPatternOf pattern σ → C m pattern)
    (containsClass : ∀ {n} {σ : Perm n}, InClass σ → C n σ)
    (invariant :
      (∀ {n} {σ τ : Perm n}, C n σ → C n τ → ValGraphIso σ τ → reflLen σ = reflLen τ) ∨
      (∀ {n} {σ τ : Perm n}, C n σ → C n τ → ValGraphIso σ τ → SameCycleType σ τ)) :
    ∀ {n} {σ : Perm n}, C n σ → InClass σ := by
  classical
  intro n σ hσ
  obtain ⟨h4231, _, _, hiso3421, hiso4312, h3, h1a, h1b, ht3421, ht4312⟩ := av3421_4312_maximal
  have contradiction_of_witness {τ : Perm 4} (hτ : C 4 τ)
      (hiso : ValGraphIso perm4231 τ) (hc : cycleCount τ = 1)
      (ht : ¬ SameCycleType perm4231 τ) : False := by
    rcases invariant with hlen | htype
    · have heq := hlen (containsClass h4231) hτ hiso
      simp [reflLen, h3, hc] at heq
    · exact ht (htype (containsClass h4231) hτ hiso)
  constructor
  · apply Classical.byContradiction
    intro h
    exact contradiction_of_witness (closed hσ (observes3421 h)) hiso3421 h1a ht3421
  · apply Classical.byContradiction
    intro h
    exact contradiction_of_witness (closed hσ (observes4312 h)) hiso4312 h1b ht4312

end Perm

end MTV
