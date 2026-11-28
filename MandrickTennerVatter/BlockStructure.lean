import MandrickTennerVatter.Av231Shift

/-!
# BlockStructure: Interval Blocks, Conjugacy Gluing, and Direct-Sum / Skew-Sum Cases

This module establishes:
1. `IsBlock`, `restrictBlock`, `replaceBlock`, and the three conjugacy-gluing theorems
   for shifts `0`, `+1`, and `-1` (independent of pattern avoidance).
2. `perm_eq_of_invAdj_eq` and `monotone_eq_of_graphIso`.
3. **Case 1 (`case1_disconnected`)**: Connected components of `invGraph σ` are self-mapped
   contiguous intervals, so disconnected inversion graphs glue directly by induction.
4. **Case 2 (`case2_coDisconnected`)**: Connected components of `(invGraph σ).compl` are
   anti-diagonal contiguous intervals (via `permRev`), and avoiding `3421, 4312` restricts
   skew-sum roots to four explicit families (`D_n`, `I_a ⊖ I_b`, `α ⊖ 1 / 1 ⊖ α`, `1 ⊖ α ⊖ 1`),
   all yielding conjugacy.
-/

namespace MTV

namespace Perm

/-! ### Part 1: Interval Blocks, Restriction, Replacement, and Conjugacy Gluing -/

/-- `σ : Perm n` maps the contiguous position interval `[p, p + m)` bijectively
    onto the contiguous value interval `[v, v + m)`. -/
def IsBlock {n : Nat} (σ : Perm n) (p v m : Nat) : Prop :=
  p + m ≤ n ∧ v + m ≤ n ∧
  ∀ x : Fin n, (p ≤ x.val ∧ x.val < p + m) ↔ (v ≤ (σ x).val ∧ (σ x).val < v + m)

theorem isBlock_symm_iff {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m) (y : Fin n) :
    (v ≤ y.val ∧ y.val < v + m) ↔ (p ≤ (σ.symm y).val ∧ (σ.symm y).val < p + m) := by
  have h := hblk.2.2 (σ.symm y)
  rw [apply_symm] at h
  exact h.symm

/-- Restrict `σ` to the block `[p, p + m) → [v, v + m)` as a `Perm m`. -/
def restrictBlock {n : Nat} (σ : Perm n) {p v m : Nat} (hblk : IsBlock σ p v m) : Perm m where
  toFun i :=
    have hin : p ≤ (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val ∧
               (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val < p + m := by
      dsimp only; have := i.isLt; omega
    have hout := (hblk.2.2 ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).mp hin
    ⟨(σ ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).val - v, by omega⟩
  invFun j :=
    have hin : v ≤ (⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩ : Fin n).val ∧
               (⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩ : Fin n).val < v + m := by
      dsimp only; have := j.isLt; omega
    have hout := (isBlock_symm_iff hblk ⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩).mp hin
    ⟨(σ.symm ⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩).val - p, by omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hin : p ≤ (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val ∧
               (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val < p + m := by
      dsimp only; have := i.isLt; omega
    have hout := (hblk.2.2 ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).mp hin
    have hmk : (⟨v + ((σ ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).val - v), by omega⟩ : Fin n) =
        σ ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hmk, symm_apply]; dsimp only; omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hin : v ≤ (⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩ : Fin n).val ∧
               (⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩ : Fin n).val < v + m := by
      dsimp only; have := j.isLt; omega
    have hout := (isBlock_symm_iff hblk ⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩).mp hin
    have hmk : (⟨p + ((σ.symm ⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩).val - p), by omega⟩ : Fin n) =
        σ.symm ⟨v + j.val, by have := hblk.2.1; have := j.isLt; omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hmk, apply_symm]; dsimp only; omega

theorem restrictBlock_val {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m)
    (i : Fin m) :
    (σ ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).val =
    v + (restrictBlock σ hblk i).val := by
  have hin : p ≤ (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val ∧
             (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n).val < p + m := by
    dsimp only; have := i.isLt; omega
  have hout := (hblk.2.2 ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩).mp hin
  change _ = v + ((σ ⟨p + i.val, _⟩).val - v)
  omega

theorem restrictBlock_invAdj {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m)
    (i j : Fin m) :
    (restrictBlock σ hblk).invAdj i j =
    σ.invAdj ⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩
             ⟨p + j.val, by have := hblk.1; have := j.isLt; omega⟩ := by
  have hi := restrictBlock_val hblk i
  have hj := restrictBlock_val hblk j
  simp only [invAdj]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Fin.lt_def]
  omega

theorem restrictBlock_inClass {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m)
    (hcls : InClass σ) : InClass (restrictBlock σ hblk) := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    apply hcls.1
    have ha := restrictBlock_val hblk a
    have hb := restrictBlock_val hblk b
    have hc := restrictBlock_val hblk c
    have hd := restrictBlock_val hblk d
    refine ⟨⟨p + a.val, by have := hblk.1; have := a.isLt; omega⟩,
            ⟨p + b.val, by have := hblk.1; have := b.isLt; omega⟩,
            ⟨p + c.val, by have := hblk.1; have := c.isLt; omega⟩,
            ⟨p + d.val, by have := hblk.1; have := d.isLt; omega⟩,
            ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [Fin.lt_def] at hab hbc hcd h1 h2 h3 ⊢; omega)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    apply hcls.2
    have ha := restrictBlock_val hblk a
    have hb := restrictBlock_val hblk b
    have hc := restrictBlock_val hblk c
    have hd := restrictBlock_val hblk d
    refine ⟨⟨p + a.val, by have := hblk.1; have := a.isLt; omega⟩,
            ⟨p + b.val, by have := hblk.1; have := b.isLt; omega⟩,
            ⟨p + c.val, by have := hblk.1; have := c.isLt; omega⟩,
            ⟨p + d.val, by have := hblk.1; have := d.isLt; omega⟩,
            ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [Fin.lt_def] at hab hbc hcd h1 h2 h3 ⊢; omega)

/-- Replace the block `[p, p + m) → [v, v + m)` of `σ` by an arbitrary `B : Perm m`. -/
def replaceBlock {n : Nat} (σ : Perm n) {p v m : Nat} (hblk : IsBlock σ p v m)
    (B : Perm m) : Perm n where
  toFun x :=
    if hx : p ≤ x.val ∧ x.val < p + m then
      let b := B ⟨x.val - p, by omega⟩
      ⟨v + b.val, by have := hblk.2.1; have := b.isLt; omega⟩
    else σ x
  invFun y :=
    if hy : v ≤ y.val ∧ y.val < v + m then
      let b := B.symm ⟨y.val - v, by omega⟩
      ⟨p + b.val, by have := hblk.1; have := b.isLt; omega⟩
    else σ.symm y
  left_inv x := by
    by_cases hx : p ≤ x.val ∧ x.val < p + m
    · simp only [hx, and_self, ↓reduceDIte]
      have hy : v ≤ v + (B ⟨x.val - p, by omega⟩).val ∧ v + (B ⟨x.val - p, by omega⟩).val < v + m := by
        have := (B ⟨x.val - p, by omega⟩).isLt; omega
      simp only [hy, and_self, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hsub : (⟨v + (B ⟨x.val - p, by omega⟩).val - v, by omega⟩ : Fin m) = B ⟨x.val - p, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub, symm_apply]; dsimp only; omega
    · simp only [hx, ↓reduceDIte]
      have hy : ¬ (v ≤ (σ x).val ∧ (σ x).val < v + m) := fun h => hx ((hblk.2.2 x).mpr h)
      simp only [hy, ↓reduceDIte, symm_apply]
  right_inv y := by
    by_cases hy : v ≤ y.val ∧ y.val < v + m
    · simp only [hy, and_self, ↓reduceDIte]
      have hx : p ≤ p + (B.symm ⟨y.val - v, by omega⟩).val ∧ p + (B.symm ⟨y.val - v, by omega⟩).val < p + m := by
        have := (B.symm ⟨y.val - v, by omega⟩).isLt; omega
      simp only [hx, and_self, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hsub : (⟨p + (B.symm ⟨y.val - v, by omega⟩).val - p, by omega⟩ : Fin m) = B.symm ⟨y.val - v, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub, apply_symm]; dsimp only; omega
    · simp only [hy, ↓reduceDIte]
      have hx : ¬ (p ≤ (σ.symm y).val ∧ (σ.symm y).val < p + m) := fun h => hy ((isBlock_symm_iff hblk y).mpr h)
      simp only [hx, ↓reduceDIte, apply_symm]

theorem replaceBlock_of_mem {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m)
    (B : Perm m) {x : Fin n} (hx : p ≤ x.val ∧ x.val < p + m) :
    (replaceBlock σ hblk B x).val = v + (B ⟨x.val - p, by omega⟩).val := by
  unfold replaceBlock
  dsimp only
  simp only [hx, and_self, ↓reduceDIte]

theorem replaceBlock_of_not_mem {n : Nat} {σ : Perm n} {p v m : Nat} (hblk : IsBlock σ p v m)
    (B : Perm m) {x : Fin n} (hx : ¬ (p ≤ x.val ∧ x.val < p + m)) :
    replaceBlock σ hblk B x = σ x := by
  unfold replaceBlock
  dsimp only
  simp only [hx, ↓reduceDIte]

/-- Build a permutation of `Fin n` acting as `ψ : Perm m` on `[p, p + m)` and identity outside. -/
def embedPerm {n : Nat} (p m : Nat) (hpm : p + m ≤ n) (ψ : Perm m) : Perm n where
  toFun x :=
    if hx : p ≤ x.val ∧ x.val < p + m then
      let b := ψ ⟨x.val - p, by omega⟩
      ⟨p + b.val, by have := b.isLt; omega⟩
    else x
  invFun y :=
    if hy : p ≤ y.val ∧ y.val < p + m then
      let b := ψ.symm ⟨y.val - p, by omega⟩
      ⟨p + b.val, by have := b.isLt; omega⟩
    else y
  left_inv x := by
    by_cases hx : p ≤ x.val ∧ x.val < p + m
    · simp only [hx, and_self, ↓reduceDIte]
      have hy : p ≤ p + (ψ ⟨x.val - p, by omega⟩).val ∧ p + (ψ ⟨x.val - p, by omega⟩).val < p + m := by
        have := (ψ ⟨x.val - p, by omega⟩).isLt; omega
      simp only [hy, and_self, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hsub : (⟨p + (ψ ⟨x.val - p, by omega⟩).val - p, by omega⟩ : Fin m) = ψ ⟨x.val - p, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub, symm_apply]; dsimp only; omega
    · simp only [hx, ↓reduceDIte]
  right_inv y := by
    by_cases hy : p ≤ y.val ∧ y.val < p + m
    · simp only [hy, and_self, ↓reduceDIte]
      have hx : p ≤ p + (ψ.symm ⟨y.val - p, by omega⟩).val ∧ p + (ψ.symm ⟨y.val - p, by omega⟩).val < p + m := by
        have := (ψ.symm ⟨y.val - p, by omega⟩).isLt; omega
      simp only [hx, and_self, ↓reduceDIte]
      apply Fin.ext; dsimp only
      have hsub : (⟨p + (ψ.symm ⟨y.val - p, by omega⟩).val - p, by omega⟩ : Fin m) = ψ.symm ⟨y.val - p, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub, apply_symm]; dsimp only; omega
    · simp only [hy, ↓reduceDIte]

theorem embedPerm_of_mem {n : Nat} (p m : Nat) (hpm : p + m ≤ n) (ψ : Perm m)
    {x : Fin n} (hx : p ≤ x.val ∧ x.val < p + m) :
    (embedPerm p m hpm ψ x).val = p + (ψ ⟨x.val - p, by omega⟩).val := by
  unfold embedPerm
  dsimp only
  simp only [hx, and_self, ↓reduceDIte]

theorem embedPerm_of_not_mem {n : Nat} (p m : Nat) (hpm : p + m ≤ n) (ψ : Perm m)
    {x : Fin n} (hx : ¬ (p ≤ x.val ∧ x.val < p + m)) :
    embedPerm p m hpm ψ x = x := by
  unfold embedPerm
  dsimp only
  simp only [hx, ↓reduceDIte]

/-- **Gluing Lemma (Shift `0`)**: If `v = p` and `restrictBlock σ hblk` is conjugate to `B`,
    then `σ` is conjugate to `replaceBlock σ hblk B`. -/
theorem replaceBlock_conjugate_shift0 {n : Nat} {σ : Perm n} {p m : Nat}
    (hblk : IsBlock σ p p m) {B : Perm m}
    (hconj : Conjugate (restrictBlock σ hblk) B) :
    Conjugate σ (replaceBlock σ hblk B) := by
  rcases hconj with ⟨γ, hγ⟩
  refine ⟨embedPerm p m hblk.1 γ, fun x => ?_⟩
  by_cases hx : p ≤ x.val ∧ x.val < p + m
  · apply Fin.ext
    let i : Fin m := ⟨x.val - p, by omega⟩
    have hΓx : (embedPerm p m hblk.1 γ x).val = p + (γ i).val := embedPerm_of_mem p m hblk.1 γ hx
    have hΓx_in : p ≤ (embedPerm p m hblk.1 γ x).val ∧ (embedPerm p m hblk.1 γ x).val < p + m := by
      have := (γ i).isLt; omega
    have hσx_in : p ≤ (σ x).val ∧ (σ x).val < p + m := (hblk.2.2 x).mp hx
    have hσx_val : (σ x).val = p + (restrictBlock σ hblk i).val := by
      have hxmk : (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n) = x := by
        apply Fin.ext; dsimp only [i]; omega
      rw [← hxmk, restrictBlock_val hblk i]
    rw [replaceBlock_of_mem hblk B hΓx_in, embedPerm_of_mem p m hblk.1 γ hσx_in]
    have harg1 : (⟨(embedPerm p m hblk.1 γ x).val - p, by omega⟩ : Fin m) = γ i := by
      apply Fin.ext; dsimp only; omega
    have harg2 : (⟨(σ x).val - p, by omega⟩ : Fin m) = restrictBlock σ hblk i := by
      apply Fin.ext; dsimp only; omega
    rw [harg1, harg2, hγ i]
  · have hσx_out : ¬ (p ≤ (σ x).val ∧ (σ x).val < p + m) := fun h => hx ((hblk.2.2 x).mpr h)
    rw [embedPerm_of_not_mem p m hblk.1 γ hx, replaceBlock_of_not_mem hblk B hx,
        embedPerm_of_not_mem p m hblk.1 γ hσx_out]

/-- **Gluing Lemma (Shift `+1`)**: If `v = p + 1` and `ShiftPlusEquiv (restrictBlock σ hblk) B`,
    then `σ` is conjugate to `replaceBlock σ hblk B`. -/
theorem replaceBlock_conjugate_shiftPlus {n : Nat} {σ : Perm n} {p m : Nat}
    (hblk : IsBlock σ p (p + 1) m) {B : Perm m}
    (hsp : ShiftPlusEquiv (restrictBlock σ hblk) B) :
    Conjugate σ (replaceBlock σ hblk B) := by
  rcases hsp with ⟨ψ, h0, hexit, hstep⟩
  refine ⟨embedPerm p m hblk.1 ψ, fun x => ?_⟩
  by_cases hx : p ≤ x.val ∧ x.val < p + m
  · apply Fin.ext
    let i : Fin m := ⟨x.val - p, by omega⟩
    have hxmk : (⟨p + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n) = x := by
      apply Fin.ext; dsimp only [i]; omega
    have hσx_val : (σ x).val = p + 1 + (restrictBlock σ hblk i).val := by
      rw [← hxmk, restrictBlock_val hblk i]
    have hΓx : (embedPerm p m hblk.1 ψ x).val = p + (ψ i).val := embedPerm_of_mem p m hblk.1 ψ hx
    have hΓx_in : p ≤ (embedPerm p m hblk.1 ψ x).val ∧ (embedPerm p m hblk.1 ψ x).val < p + m := by
      have := (ψ i).isLt; omega
    have harg1 : (⟨(embedPerm p m hblk.1 ψ x).val - p, by omega⟩ : Fin m) = ψ i := by
      apply Fin.ext; dsimp only; omega
    rw [replaceBlock_of_mem hblk B hΓx_in, harg1]
    by_cases hlast : (restrictBlock σ hblk i).val + 1 = m
    · have hBlast : (B (ψ i)).val + 1 = m := (hexit i).mp hlast
      have hσx_out : ¬ (p ≤ (σ x).val ∧ (σ x).val < p + m) := by omega
      rw [embedPerm_of_not_mem p m hblk.1 ψ hσx_out]
      omega
    · have hlt : (restrictBlock σ hblk i).val + 1 < m := by have := (restrictBlock σ hblk i).isLt; omega
      have hBlt : (B (ψ i)).val + 1 < m := by
        have hne : (B (ψ i)).val + 1 ≠ m := fun h => hlast ((hexit i).mpr h)
        have := (B (ψ i)).isLt; omega
      have hσx_in : p ≤ (σ x).val ∧ (σ x).val < p + m := by omega
      rw [embedPerm_of_mem p m hblk.1 ψ hσx_in]
      have harg2 : (⟨(σ x).val - p, by omega⟩ : Fin m) = ⟨(restrictBlock σ hblk i).val + 1, hlt⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [harg2, hstep i hlt hBlt]
      dsimp only; omega
  · have hσx_notv : ¬ (p + 1 ≤ (σ x).val ∧ (σ x).val < p + 1 + m) := fun h => hx ((hblk.2.2 x).mpr h)
    rw [embedPerm_of_not_mem p m hblk.1 ψ hx, replaceBlock_of_not_mem hblk B hx]
    by_cases hσx_in : p ≤ (σ x).val ∧ (σ x).val < p + m
    · apply Fin.ext
      have hσx_eq : (σ x).val = p := by omega
      have hm_pos : 0 < m := by omega
      rw [embedPerm_of_mem p m hblk.1 ψ hσx_in]
      have harg : (⟨(σ x).val - p, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [harg, h0 hm_pos]; dsimp only; omega
    · rw [embedPerm_of_not_mem p m hblk.1 ψ hσx_in]

/-- **Gluing Lemma (Shift `-1`)**: If `p = v + 1` and `ShiftMinusEquiv (restrictBlock σ hblk) B`,
    then `σ` is conjugate to `replaceBlock σ hblk B`. -/
theorem replaceBlock_conjugate_shiftMinus {n : Nat} {σ : Perm n} {v m : Nat}
    (hblk : IsBlock σ (v + 1) v m) {B : Perm m}
    (hsm : ShiftMinusEquiv (restrictBlock σ hblk) B) :
    Conjugate σ (replaceBlock σ hblk B) := by
  rcases hsm with ⟨ψ, hlast, hexit, hstep⟩
  refine ⟨embedPerm (v + 1) m hblk.1 ψ, fun x => ?_⟩
  by_cases hx : v + 1 ≤ x.val ∧ x.val < v + 1 + m
  · apply Fin.ext
    let i : Fin m := ⟨x.val - (v + 1), by omega⟩
    have hxmk : (⟨v + 1 + i.val, by have := hblk.1; have := i.isLt; omega⟩ : Fin n) = x := by
      apply Fin.ext; dsimp only [i]; omega
    have hσx_val : (σ x).val = v + (restrictBlock σ hblk i).val := by
      rw [← hxmk, restrictBlock_val hblk i]
    have hΓx : (embedPerm (v + 1) m hblk.1 ψ x).val = v + 1 + (ψ i).val := embedPerm_of_mem (v + 1) m hblk.1 ψ hx
    have hΓx_in : v + 1 ≤ (embedPerm (v + 1) m hblk.1 ψ x).val ∧ (embedPerm (v + 1) m hblk.1 ψ x).val < v + 1 + m := by
      have := (ψ i).isLt; omega
    have harg1 : (⟨(embedPerm (v + 1) m hblk.1 ψ x).val - (v + 1), by omega⟩ : Fin m) = ψ i := by
      apply Fin.ext; dsimp only; omega
    rw [replaceBlock_of_mem hblk B hΓx_in, harg1]
    by_cases hzero : (restrictBlock σ hblk i).val = 0
    · have hBzero : (B (ψ i)).val = 0 := (hexit i).mp hzero
      have hσx_out : ¬ (v + 1 ≤ (σ x).val ∧ (σ x).val < v + 1 + m) := by omega
      rw [embedPerm_of_not_mem (v + 1) m hblk.1 ψ hσx_out]
      omega
    · have hpos : 0 < (restrictBlock σ hblk i).val := by omega
      have hBpos : 0 < (B (ψ i)).val := by
        have hne : (B (ψ i)).val ≠ 0 := fun h => hzero ((hexit i).mpr h)
        omega
      have hσx_in : v + 1 ≤ (σ x).val ∧ (σ x).val < v + 1 + m := by
        have := (restrictBlock σ hblk i).isLt; omega
      rw [embedPerm_of_mem (v + 1) m hblk.1 ψ hσx_in]
      have harg2 : (⟨(σ x).val - (v + 1), by omega⟩ : Fin m) = ⟨(restrictBlock σ hblk i).val - 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [harg2, hstep i hpos hBpos]
      dsimp only; omega
  · have hσx_notv : ¬ (v ≤ (σ x).val ∧ (σ x).val < v + m) := fun h => hx ((hblk.2.2 x).mpr h)
    rw [embedPerm_of_not_mem (v + 1) m hblk.1 ψ hx, replaceBlock_of_not_mem hblk B hx]
    by_cases hσx_in : v + 1 ≤ (σ x).val ∧ (σ x).val < v + 1 + m
    · apply Fin.ext
      have hσx_eq : (σ x).val = v + m := by omega
      have hm_pos : 0 < m := by omega
      rw [embedPerm_of_mem (v + 1) m hblk.1 ψ hσx_in]
      have harg : (⟨(σ x).val - (v + 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [harg, hlast hm_pos]; dsimp only; omega
    · rw [embedPerm_of_not_mem (v + 1) m hblk.1 ψ hσx_in]

/-! ### Part 2: Order-Preserving & Inversion-Graph Uniqueness Helpers -/

theorem perm_eq_id_of_mono {n : Nat} (ψ : Perm n) (hψ : ∀ i j : Fin n, i < j → ψ i < ψ j) :
    ∀ i, ψ i = i := by
  have hge : ∀ (k : Nat) (hk : k < n), k ≤ (ψ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt := hψ ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      simp only [Fin.lt_def] at hlt; omega
  have hsymm_mono : ∀ i j : Fin n, i < j → ψ.symm i < ψ.symm j := by
    intro i j hij
    apply Classical.byContradiction
    intro hge'
    have hne : (ψ.symm j).val ≠ (ψ.symm i).val := fun h => by
      have := congrArg ψ (Fin.ext h); rw [apply_symm, apply_symm] at this; subst this
      simp only [Fin.lt_def] at hij; omega
    have hlt : ψ.symm j < ψ.symm i := by simp only [Fin.lt_def] at hge' ⊢; omega
    have := hψ _ _ hlt; rw [apply_symm, apply_symm] at this; simp only [Fin.lt_def] at hij this; omega
  have hge_s : ∀ (k : Nat) (hk : k < n), k ≤ (ψ.symm ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt := hsymm_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      simp only [Fin.lt_def] at hlt; omega
  intro i
  apply Fin.ext
  have h1 : i.val ≤ (ψ i).val := hge i.val i.isLt
  have h2 : (ψ i).val ≤ (ψ.symm (ψ i)).val := hge_s (ψ i).val (ψ i).isLt
  rw [symm_apply] at h2
  omega

theorem perm_eq_of_invAdj_eq {n : Nat} {π ρ : Perm n} (h : ∀ i j, π.invAdj i j = ρ.invAdj i j) :
    π = ρ := by
  have hmono : ∀ a b : Fin n, a < b → ρ (π.symm a) < ρ (π.symm b) := by
    intro a b hab
    let i := π.symm a
    let j := π.symm b
    have hπij : π i < π j := by simp [i, j, hab]
    have hij_ne : i ≠ j := fun heq => by
      have := congrArg π heq; simp [i, j] at this; subst this; simp only [Fin.lt_def] at hab; omega
    have hne_ρ : (ρ i).val ≠ (ρ j).val := fun heq => hij_ne (ρ.injective (Fin.ext heq))
    have heq := h i j
    simp only [invAdj] at heq
    have hiff : ((i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)) ↔
                ((i < j ∧ ρ j < ρ i) ∨ (j < i ∧ ρ i < ρ j)) := by
      have h1 := congrArg (· = true) heq
      simp only [decide_eq_true_eq] at h1
      exact Iff.of_eq h1
    have hne_p : i.val ≠ j.val := fun he => hij_ne (Fin.ext he)
    change ρ i < ρ j
    simp only [Fin.lt_def] at hπij hiff ⊢
    omega
  have hid := perm_eq_id_of_mono (Perm.comp ρ π.symm) hmono
  cases π with | mk f1 g1 l1 r1 =>
  cases ρ with | mk f2 g2 l2 r2 =>
  have hfeq : f1 = f2 := by
    funext x
    have := hid (f1 x)
    simp only [Perm.comp, Perm.symm] at this
    rw [l1 x] at this
    exact this.symm
  subst hfeq
  have hgeq : g1 = g2 := by
    funext y
    have h1 := r1 y
    have h2 := r2 y
    have : f1 (g1 y) = f1 (g2 y) := h1.trans h2.symm
    have h3 := congrArg g1 this
    rw [l1, l1] at h3
    exact h3
  subst hgeq
  rfl

theorem perm_eq_rev_of_anti {n : Nat} (ψ : Perm n) (hψ : ∀ i j : Fin n, i < j → ψ j < ψ i) :
    ∀ i, ψ i = rev n i := by
  have hmono : ∀ i j : Fin n, i < j → rev n (ψ i) < rev n (ψ j) := fun i j hij =>
    (rev_lt_iff _ _).mpr (hψ i j hij)
  have hid := perm_eq_id_of_mono (Perm.comp (rev n) ψ) hmono
  intro i
  have h := congrArg (rev n) (hid i)
  simpa [Perm.comp, rev_rev] using h

theorem perm_eq_of_monotone_graphIso {m : Nat} {A B : Perm m} (hiso : GraphIso A B)
    (hmono : (∀ i j : Fin m, i < j → A i < A j) ∨ (∀ i j : Fin m, i < j → A j < A i)) :
    A = B := by
  rcases hiso with ⟨φ, hφ⟩
  apply perm_eq_of_invAdj_eq
  intro i j
  rcases hmono with hinc | hdec
  · have hA0 : ∀ u v : Fin m, A.invAdj u v = false := by
      intro u v
      simp only [invAdj, decide_eq_false_iff_not]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have := hinc u v h1; simp only [Fin.lt_def] at h2 this; omega
      · have := hinc v u h1; simp only [Fin.lt_def] at h2 this; omega
    have hB0 : B.invAdj i j = false := by
      have := hφ (φ.symm i) (φ.symm j)
      rw [apply_symm, apply_symm, hA0] at this
      exact this.symm
    rw [hA0 i j, hB0]
  · have hA1 : ∀ u v : Fin m, u ≠ v → A.invAdj u v = true := by
      intro u v huv
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      simp only [invAdj, decide_eq_true_eq]
      by_cases hlt : u < v
      · exact Or.inl ⟨hlt, hdec u v hlt⟩
      · have hgt : v < u := by simp only [Fin.lt_def] at hlt ⊢; omega
        exact Or.inr ⟨hgt, hdec v u hgt⟩
    by_cases hij : i = j
    · subst hij
      have h1 : A.invAdj i i = false := (Graph.invGraph A).irrefl i
      have h2 : B.invAdj i i = false := (Graph.invGraph B).irrefl i
      rw [h1, h2]
    · have hB1 : B.invAdj i j = true := by
        have hne : φ.symm i ≠ φ.symm j := fun h => hij (by have := congrArg φ h; simpa [apply_symm] using this)
        have := hφ (φ.symm i) (φ.symm j)
        rw [apply_symm, apply_symm, hA1 _ _ hne] at this
        exact this.symm
      rw [hA1 i j hij, hB1]

/-! ### Part 3: Case 1 — Connected Components of `invGraph σ` & Disconnected Gluing -/

/-- Helper: If `σ` has no inversions crossing a cut `a` (i.e. `x < a ≤ y → σ x < σ y`),
    then `σ` preserves `{x | x < a}`. -/
theorem perm_preserves_prefix_of_cut {n : Nat} {σ : Perm n} (a : Nat)
    (hcut : ∀ x y : Fin n, x.val < a → a ≤ y.val → σ x < σ y) (x : Fin n) :
    x.val < a ↔ (σ x).val < a := by
  have hcount_eq : finCount (fun y : Fin n => decide ((σ y).val < a)) =
                   finCount (fun y : Fin n => decide (y.val < a)) :=
    finCount_eq_of_bij _ _ σ σ.symm
      (fun y hy => ⟨hy, symm_apply σ y⟩)
      (fun y hy => ⟨by simpa [apply_symm] using hy, apply_symm σ y⟩)
  constructor
  · intro hxa
    apply Classical.byContradiction
    intro hσx
    let L1 := (List.finRange n).filter (fun y => decide ((σ y).val < a))
    let L2 := (List.finRange n).filter (fun y => decide (y.val < a))
    have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hxa]⟩
    have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
      intro y hy
      rw [List.mem_filter] at hy
      have hσy : (σ y).val < a := by simpa using hy.2
      have hya : y.val < a := by
        apply Classical.byContradiction
        intro hge
        have := hcut x y hxa (by omega)
        simp only [Fin.lt_def] at this; omega
      have hyx : y ≠ x := fun h => by subst h; exact hσx hσy
      rw [List.mem_erase_of_ne hyx, List.mem_filter]
      exact ⟨List.mem_finRange y, by simp [hya]⟩
    have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange n).filter _) hsub
    have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
    have h3 : 0 < L2.length := List.length_pos_of_mem hx2
    simp only [finCount, List.countP_eq_length_filter] at hcount_eq
    change L1.length = L2.length at hcount_eq
    omega
  · intro hσx
    apply Classical.byContradiction
    intro hge
    let L1 := (List.finRange n).filter (fun y => decide (y.val < a))
    let L2 := (List.finRange n).filter (fun y => decide ((σ y).val < a))
    have hx2 : x ∈ L2 := by rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hσx]⟩
    have hsub : ∀ y ∈ L1, y ∈ L2.erase x := by
      intro y hy
      rw [List.mem_filter] at hy
      have hya : y.val < a := by simpa using hy.2
      have hyx : y ≠ x := fun h => by subst h; omega
      have hσy : (σ y).val < a := by
        have := hcut y x hya (by omega)
        simp only [Fin.lt_def] at this; omega
      rw [List.mem_erase_of_ne hyx, List.mem_filter]
      exact ⟨List.mem_finRange y, by simp [hσy]⟩
    have h1 := list_length_le_of_nodup_subset L1 (L2.erase x) ((List.nodup_finRange n).filter _) hsub
    have h2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
    have h3 : 0 < L2.length := List.length_pos_of_mem hx2
    simp only [finCount, List.countP_eq_length_filter] at hcount_eq
    change L2.length = L1.length at hcount_eq
    omega

/-- Any connected component of `invGraph σ` is a contiguous interval `[p, p + m)`
    mapping bijectively onto `[p, p + m)`! -/
theorem connComp_isBlock {n : Nat} (σ : Perm n) (x : Fin n) :
    ∃ (p m : Nat), 0 < m ∧ p + m ≤ n ∧
      (∀ z : Fin n, (Graph.invGraph σ).Reach x z ↔ p ≤ z.val ∧ z.val < p + m) ∧
      IsBlock σ p p m := by
  classical
  let C : Fin n → Bool := fun z => decide ((Graph.invGraph σ).Reach x z)
  have hCx : C x = true := by simp [C, Graph.Reach.refl]
  have hCpos : 0 < finCount C := by
    have := rankIn_lt_finCount C hCx; omega
  let a := nthOf C 0 hCpos
  let b := nthOf C (finCount C - 1) (by omega)
  have ha_in : (Graph.invGraph σ).Reach x a := by simpa [C] using nthOf_mem C 0 hCpos
  have hb_in : (Graph.invGraph σ).Reach x b := by simpa [C] using nthOf_mem C (finCount C - 1) (by omega)
  have ha_min : ∀ z : Fin n, (Graph.invGraph σ).Reach x z → a ≤ z := by
    intro z hz
    have hCz : C z = true := by simp [C, hz]
    apply Classical.byContradiction
    intro hlt
    have hza : z < a := by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega
    have hr := rankIn_strict_mono C hCz hza
    rw [rankIn_nthOf C 0 hCpos] at hr; omega
  have hb_max : ∀ z : Fin n, (Graph.invGraph σ).Reach x z → z ≤ b := by
    intro z hz
    have hCz : C z = true := by simp [C, hz]
    apply Classical.byContradiction
    intro hgt
    have hbz : b < z := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
    have hr1 := rankIn_strict_mono C (nthOf_mem C (finCount C - 1) (by omega)) hbz
    rw [rankIn_nthOf C (finCount C - 1) (by omega)] at hr1
    have hr2 := rankIn_lt_finCount C hCz
    omega
  -- Contiguity: every `y` with `a ≤ y ≤ b` lies in the component `C`!
  have hcontig : ∀ y : Fin n, a ≤ y → y ≤ b → (Graph.invGraph σ).Reach x y := by
    intro y hay hyb
    apply Classical.byContradiction
    intro hny
    -- `y` is non-adjacent to every vertex of `C`, so no edge of `C` can cross `y`!
    have hno_edge : ∀ z : Fin n, (Graph.invGraph σ).Reach x z → σ.invAdj y z = false := by
      intro z hz
      cases h : σ.invAdj y z
      · rfl
      · exfalso; exact hny (Graph.Reach.step hz (by rw [(Graph.invGraph σ).symm]; exact h))
    have hstay : ∀ z : Fin n, (Graph.invGraph σ).Reach a z → z < y := by
      intro z hrz
      induction hrz with
      | refl =>
        have hne : a ≠ y := fun h => hny (h ▸ ha_in)
        have h2 : a.val ≠ y.val := fun h => hne (Fin.ext h)
        simp only [Fin.lt_def, Fin.le_def] at hay ⊢; omega
      | @step u v hru huv ih =>
        have hru' : (Graph.invGraph σ).Reach x u := Graph.reach_trans ha_in hru
        have hrv' : (Graph.invGraph σ).Reach x v := Graph.Reach.step hru' huv
        have hvy_ne : v ≠ y := fun h => hny (h ▸ hrv')
        apply Classical.byContradiction
        intro hge
        have hyv : y < v := by
          have : v.val ≠ y.val := fun h => hvy_ne (Fin.ext h)
          simp only [Fin.lt_def] at hge ⊢; omega
        have hnu := hno_edge u hru'
        have hnv := hno_edge v hrv'
        simp only [invAdj, decide_eq_false_iff_not] at hnu hnv
        have hσu_lt : σ u < σ y := by
          have hne_v : (σ u).val ≠ (σ y).val := fun h => by
            have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at ih; omega
          simp only [Fin.lt_def] at ih hnu ⊢; omega
        have hσy_lt : σ y < σ v := by
          have hne_v : (σ y).val ≠ (σ v).val := fun h => by
            have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at hyv; omega
          simp only [Fin.lt_def] at hyv hnv ⊢; omega
        change σ.invAdj u v = true at huv
        simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at huv
        simp only [Fin.lt_def] at ih hyv hσu_lt hσy_lt
        omega
    have hab_r : (Graph.invGraph σ).Reach a b := Graph.reach_trans (Graph.reach_symm ha_in) hb_in
    have hby := hstay b hab_r
    simp only [Fin.lt_def, Fin.le_def] at hyb hby; omega
  have hcomp_iff : ∀ z : Fin n, (Graph.invGraph σ).Reach x z ↔ a.val ≤ z.val ∧ z.val < b.val + 1 := by
    intro z
    constructor
    · intro hz; have h1 := ha_min z hz; have h2 := hb_max z hz; simp only [Fin.le_def] at h1 h2; omega
    · rintro ⟨h1, h2⟩; exact hcontig z (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
  have hab_le : a.val ≤ b.val := by have := hb_max a ha_in; simp only [Fin.le_def] at this; omega
  let p := a.val
  let m := b.val + 1 - a.val
  have hm_pos : 0 < m := by omega
  have hpm_le : p + m ≤ n := by have := b.isLt; omega
  -- Show `σ` preserves `< p` and `< p + m` using `perm_preserves_prefix_of_cut`!
  have hcut_p : ∀ u v : Fin n, u.val < p → p ≤ v.val → σ u < σ v := by
    intro u v hu hv
    have hnu : ¬ (Graph.invGraph σ).Reach x u := fun h => by have := (hcomp_iff u).mp h; omega
    have hno_ua : σ.invAdj u a = false := by
      cases h : σ.invAdj u a; rfl; exfalso; exact hnu (Graph.Reach.step ha_in (by rw [(Graph.invGraph σ).symm]; exact h))
    have hσu_a : σ u < σ a := by
      have hne : (σ u).val ≠ (σ a).val := fun h => by
        have := congrArg Fin.val (σ.injective (Fin.ext h)); omega
      simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_ua ⊢; omega
    by_cases hva : v = a
    · subst hva; exact hσu_a
    · by_cases hrv : (Graph.invGraph σ).Reach x v
      · have hno_uv : σ.invAdj u v = false := by
          cases h : σ.invAdj u v; rfl; exfalso; exact hnu (Graph.Reach.step hrv (by rw [(Graph.invGraph σ).symm]; exact h))
        have hne : (σ u).val ≠ (σ v).val := fun h => by
          have := congrArg Fin.val (σ.injective (Fin.ext h)); omega
        simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_uv ⊢; omega
      · have hno_av : σ.invAdj a v = false := by
          cases h : σ.invAdj a v; rfl; exfalso; exact hrv (Graph.Reach.step ha_in h)
        have hσa_v : σ a < σ v := by
          have hne_p : a.val ≠ v.val := fun h => hva (Fin.ext h.symm)
          have hne_v : (σ a).val ≠ (σ v).val := fun h => hva (σ.injective (Fin.ext h.symm))
          simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_av ⊢; omega
        exact Nat.lt_trans hσu_a hσa_v
  have hcut_pm : ∀ u v : Fin n, u.val < p + m → p + m ≤ v.val → σ u < σ v := by
    intro u v hu hv
    have hnv : ¬ (Graph.invGraph σ).Reach x v := fun h => by have := (hcomp_iff v).mp h; omega
    have hno_bv : σ.invAdj b v = false := by
      cases h : σ.invAdj b v; rfl; exfalso; exact hnv (Graph.Reach.step hb_in h)
    have hσb_v : σ b < σ v := by
      have hne : (σ b).val ≠ (σ v).val := fun h => by
        have := congrArg Fin.val (σ.injective (Fin.ext h)); omega
      simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_bv ⊢; omega
    by_cases hub : u = b
    · subst hub; exact hσb_v
    · by_cases hru : (Graph.invGraph σ).Reach x u
      · have hno_uv : σ.invAdj u v = false := by
          cases h : σ.invAdj u v; rfl; exfalso; exact hnv (Graph.Reach.step hru h)
        have hne : (σ u).val ≠ (σ v).val := fun h => by
          have := congrArg Fin.val (σ.injective (Fin.ext h)); omega
        simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_uv ⊢; omega
      · have hno_ub : σ.invAdj u b = false := by
          cases h : σ.invAdj u b; rfl; exfalso; exact hru (Graph.Reach.step hb_in (by rw [(Graph.invGraph σ).symm]; exact h))
        have hσu_b : σ u < σ b := by
          have hne_p : u.val ≠ b.val := fun h => hub (Fin.ext h)
          have hne_v : (σ u).val ≠ (σ b).val := fun h => hub (σ.injective (Fin.ext h))
          simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_ub ⊢; omega
        exact Nat.lt_trans hσu_b hσb_v
  refine ⟨p, m, hm_pos, hpm_le, fun z => by rw [hcomp_iff z]; omega, hpm_le, hpm_le, fun z => ?_⟩
  have h1 := perm_preserves_prefix_of_cut p hcut_p z
  have h2 := perm_preserves_prefix_of_cut (p + m) hcut_pm z
  omega

/-- **Case 1**: If `invGraph σ` is disconnected, then `GraphIso σ τ` yields `Conjugate σ τ`
    from the strong induction hypothesis on smaller lengths. -/
theorem case1_disconnected {n : Nat} {σ τ : Perm n}
    (hσ : InClass σ) (hτ : InClass τ) (hiso : GraphIso σ τ)
    (hdisc : ¬ Graph.IsConnected (Graph.invGraph σ))
    (ih : ∀ m, m < n → ∀ A B : Perm m, InClass A → InClass B → GraphIso A B → Conjugate A B) :
    Conjugate σ τ := by
  classical
  rcases hiso with ⟨φ, hφ⟩
  have hreach_φ : ∀ x y, (Graph.invGraph σ).Reach x y ↔ (Graph.invGraph τ).Reach (φ x) (φ y) := by
    intro x y
    constructor
    · intro hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih' => exact Graph.Reach.step ih' (by change τ.invAdj _ _ = true; rw [← hφ]; exact hadj)
    · intro hr
      have hback : ∀ u v, (Graph.invGraph τ).Reach u v → (Graph.invGraph σ).Reach (φ.symm u) (φ.symm v) := by
        intro u v h; induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih' => exact Graph.Reach.step ih' (by change σ.invAdj _ _ = true; rw [hφ, apply_symm, apply_symm]; exact hadj)
      simpa [symm_apply] using hback (φ x) (φ y) hr
  -- For any `P : Perm n` and `x`, canonically extract `(p, m)` of `x`'s connected component!
  let cP (P : Perm n) (x : Fin n) : Nat := (Classical.choose (connComp_isBlock P x))
  let cM (P : Perm n) (x : Fin n) : Nat := (Classical.choose (Classical.choose_spec (connComp_isBlock P x)))
  have hcSpec : ∀ (P : Perm n) (x : Fin n),
      0 < cM P x ∧ cP P x + cM P x ≤ n ∧
      (∀ z : Fin n, (Graph.invGraph P).Reach x z ↔ cP P x ≤ z.val ∧ z.val < cP P x + cM P x) ∧
      IsBlock P (cP P x) (cP P x) (cM P x) := fun P x =>
    Classical.choose_spec (Classical.choose_spec (connComp_isBlock P x))
  -- Equal components have identical `(cP, cM)`!
  have hcEq : ∀ (P : Perm n) (x y : Fin n), (Graph.invGraph P).Reach x y →
      cP P x = cP P y ∧ cM P x = cM P y := by
    intro P x y hxy
    have hx := hcSpec P x
    have hy := hcSpec P y
    have hiff : ∀ z : Fin n, (cP P x ≤ z.val ∧ z.val < cP P x + cM P x) ↔
                             (cP P y ≤ z.val ∧ z.val < cP P y + cM P y) := fun z => by
      rw [← hx.2.2.1 z, ← hy.2.2.1 z]
      exact ⟨fun h => Graph.reach_trans (Graph.reach_symm hxy) h, fun h => Graph.reach_trans hxy h⟩
    have h1 := (hiff ⟨cP P x, by omega⟩).mp (by dsimp only; omega)
    have h2 := (hiff ⟨cP P y, by omega⟩).mpr (by dsimp only; omega)
    have h3 := (hiff ⟨cP P x + cM P x - 1, by omega⟩).mp (by dsimp only; omega)
    have h4 := (hiff ⟨cP P y + cM P y - 1, by omega⟩).mpr (by dsimp only; omega)
    dsimp only at h1 h2 h3 h4
    omega
  -- Every component of `σ` has size `< n` (since `invGraph σ` is disconnected)!
  have hm_lt : ∀ x : Fin n, cM σ x < n := by
    intro x
    have hx := hcSpec σ x
    apply Classical.byContradiction
    intro hge
    have heq : cP σ x = 0 ∧ cM σ x = n := by omega
    apply hdisc
    intro u v
    have hxu : (Graph.invGraph σ).Reach x u := (hx.2.2.1 u).mpr (by have := u.isLt; omega)
    have hxv : (Graph.invGraph σ).Reach x v := (hx.2.2.1 v).mpr (by have := v.isLt; omega)
    exact Graph.reach_trans (Graph.reach_symm hxu) hxv
  -- Matched components have the EXACT same size: `cM σ x = cM τ (φ x)`!
  have hm_eq : ∀ x : Fin n, cM σ x = cM τ (φ x) := by
    intro x
    have hx := hcSpec σ x
    have hφx := hcSpec τ (φ x)
    have hcnt : finCount (fun z : Fin n => decide ((Graph.invGraph σ).Reach x z)) =
                finCount (fun z : Fin n => decide ((Graph.invGraph τ).Reach (φ x) z)) :=
      finCount_eq_of_bij _ _ φ φ.symm
        (fun z hz => ⟨by simp only [decide_eq_true_eq] at hz ⊢; exact (hreach_φ x z).mp hz, symm_apply φ z⟩)
        (fun z hz => ⟨by simp only [decide_eq_true_eq] at hz ⊢; exact (hreach_φ x (φ.symm z)).mpr (by rw [apply_symm]; exact hz), apply_symm φ z⟩)
    have hcnt_interval : ∀ (p m : Nat), p + m ≤ n →
        finCount (fun z : Fin n => decide (p ≤ z.val ∧ z.val < p + m)) = m := by
      intro p m hpm
      have hsp : ∀ z : Fin n, decide (z.val < p + m) = (decide (z.val < p) || decide (p ≤ z.val ∧ z.val < p + m)) := by
        intro z; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have htot := finCount_lt (m := n) (p + m) hpm
      rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
      · rw [finCount_lt (m := n) p (by omega)] at htot; omega
      · intro z ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
    have h1 : finCount (fun z : Fin n => decide ((Graph.invGraph σ).Reach x z)) = cM σ x := by
      rw [finCount_congr _ (fun z : Fin n => decide (cP σ x ≤ z.val ∧ z.val < cP σ x + cM σ x))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact hx.2.2.1 z)]
      exact hcnt_interval _ _ hx.2.1
    have h2 : finCount (fun z : Fin n => decide ((Graph.invGraph τ).Reach (φ x) z)) = cM τ (φ x) := by
      rw [finCount_congr _ (fun z : Fin n => decide (cP τ (φ x) ≤ z.val ∧ z.val < cP τ (φ x) + cM τ (φ x)))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact hφx.2.2.1 z)]
      exact hcnt_interval _ _ hφx.2.1
    omega
  -- For each component representative `r` (indexed by `p_r := cP σ r`), choose a conjugator `γ_r : Perm (cM σ r)`!
  -- To depend ONLY on the component (not on which `x` in the component), anchor at `rep x := ⟨cP σ x, _⟩`!
  let repσ (x : Fin n) : Fin n := ⟨cP σ x, by have := (hcSpec σ x).1; have := (hcSpec σ x).2.1; omega⟩
  have hrep_reach : ∀ x : Fin n, (Graph.invGraph σ).Reach x (repσ x) := fun x => by
    have hx := hcSpec σ x
    exact (hx.2.2.1 (repσ x)).mpr (by dsimp only [repσ]; omega)
  have hrep_eq : ∀ x y : Fin n, (Graph.invGraph σ).Reach x y → repσ x = repσ y := fun x y hxy => by
    apply Fin.ext; exact (hcEq σ x y hxy).1
  have hconj_comp : ∀ r : Fin n,
      let p := cP σ r
      let q := cP τ (φ r)
      let m := cM σ r
      have hblkA : IsBlock σ p p m := (hcSpec σ r).2.2.2
      have hblkB : IsBlock τ q q m := by
        have h := (hcSpec τ (φ r)).2.2.2
        rwa [← hm_eq r] at h
      Conjugate (restrictBlock σ hblkA) (restrictBlock τ hblkB) := by
    intro r p q m hblkA hblkB
    apply ih m (hm_lt r) _ _ (restrictBlock_inClass hblkA hσ) (restrictBlock_inClass hblkB hτ)
    -- `φ` restricts to a graph isomorphism between `restrictBlock σ hblkA` and `restrictBlock τ hblkB`!
    have hφ_maps : ∀ i : Fin m, q ≤ (φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩).val ∧
        (φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩).val < q + m := by
      intro i
      have hr_in : (Graph.invGraph σ).Reach r ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩ :=
        ((hcSpec σ r).2.2.1 _).mpr (by dsimp only; have := i.isLt; omega)
      have hτ_in := (hreach_φ r _).mp hr_in
      have h := ((hcSpec τ (φ r)).2.2.1 _).mp hτ_in
      have hme := hm_eq r
      omega
    have hφinv_maps : ∀ j : Fin m, p ≤ (φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩).val ∧
        (φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩).val < p + m := by
      intro j
      have hme := hm_eq r
      have hτ_in : (Graph.invGraph τ).Reach (φ r) ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩ :=
        ((hcSpec τ (φ r)).2.2.1 _).mpr (by dsimp only; have := j.isLt; omega)
      have hr_in : (Graph.invGraph σ).Reach r (φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩) :=
        (hreach_φ r _).mpr (by rw [apply_symm]; exact hτ_in)
      exact ((hcSpec σ r).2.2.1 _).mp hr_in
    let ψ : Perm m := {
      toFun := fun i => ⟨(φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩).val - q, by have := hφ_maps i; omega⟩
      invFun := fun j => ⟨(φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩).val - p, by have := hφinv_maps j; omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have h1 := hφ_maps i
        have hmk : (⟨q + ((φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩).val - q), by omega⟩ : Fin n) =
            φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
        rw [hmk, symm_apply]; dsimp only; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        have h1 := hφinv_maps j
        have hmk : (⟨p + ((φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩).val - p), by omega⟩ : Fin n) =
            φ.symm ⟨q + j.val, by have := hblkB.1; have := j.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
        rw [hmk, apply_symm]; dsimp only; omega
    }
    refine ⟨ψ, fun i j => ?_⟩
    rw [restrictBlock_invAdj hblkA i j, restrictBlock_invAdj hblkB (ψ i) (ψ j), hφ]
    have hmk1 : (⟨q + (ψ i).val, by have := hblkB.1; have := (ψ i).isLt; omega⟩ : Fin n) =
        φ ⟨p + i.val, by have := hblkA.1; have := i.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [ψ]; have := hφ_maps i; omega
    have hmk2 : (⟨q + (ψ j).val, by have := hblkB.1; have := (ψ j).isLt; omega⟩ : Fin n) =
        φ ⟨p + j.val, by have := hblkA.1; have := j.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [ψ]; have := hφ_maps j; omega
    rw [hmk1, hmk2]
  -- Choose `γOf r : Perm (cM σ r)` for each `r`!
  let γOf (r : Fin n) : Perm (cM σ r) := Classical.choose (hconj_comp r)
  have hγOf : ∀ (r : Fin n) (i : Fin (cM σ r)),
      let hblkA : IsBlock σ (cP σ r) (cP σ r) (cM σ r) := (hcSpec σ r).2.2.2
      let hblkB : IsBlock τ (cP τ (φ r)) (cP τ (φ r)) (cM σ r) := by
        have h := (hcSpec τ (φ r)).2.2.2; rwa [← hm_eq r] at h
      restrictBlock τ hblkB (γOf r i) = γOf r (restrictBlock σ hblkA i) := fun r =>
    Classical.choose_spec (hconj_comp r)
  -- Paste all `γOf (repσ x)` into a global conjugator `Γ : Perm n`!
  let ΓFun : Fin n → Fin n := fun x =>
    let r := repσ x
    have hxr : (Graph.invGraph σ).Reach x r := hrep_reach x
    have hx_in : cP σ r ≤ x.val ∧ x.val < cP σ r + cM σ r := ((hcSpec σ r).2.2.1 x).mp (Graph.reach_symm hxr)
    have hq_le : cP τ (φ r) + cM σ r ≤ n := by have := (hcSpec τ (φ r)).2.1; have := hm_eq r; omega
    let g := γOf r ⟨x.val - cP σ r, by omega⟩
    ⟨cP τ (φ r) + g.val, by have := g.isLt; omega⟩
  let ΓInv : Fin n → Fin n := fun y =>
    let r := repσ (φ.symm y)
    have h1 : (Graph.invGraph σ).Reach (φ.symm y) r := hrep_reach (φ.symm y)
    have h2 : (Graph.invGraph τ).Reach (φ r) y := by
      have := (hreach_φ r (φ.symm y)).mp (Graph.reach_symm h1)
      rwa [apply_symm] at this
    have hy_in : cP τ (φ r) ≤ y.val ∧ y.val < cP τ (φ r) + cM σ r := by
      have := ((hcSpec τ (φ r)).2.2.1 y).mp h2
      have := hm_eq r; omega
    let g := (γOf r).symm ⟨y.val - cP τ (φ r), by omega⟩
    ⟨cP σ r + g.val, by have := (hcSpec σ r).2.1; have := g.isLt; omega⟩
  have hΓFun_val : ∀ (x r : Fin n) (hr : repσ x = r) (hx : cP σ r ≤ x.val ∧ x.val < cP σ r + cM σ r),
      (ΓFun x).val = cP τ (φ r) + (γOf r ⟨x.val - cP σ r, by omega⟩).val := by
    intro x r hr _; subst hr; rfl
  have hΓInv_val : ∀ (y r : Fin n) (hr : repσ (φ.symm y) = r)
      (hy : cP τ (φ r) ≤ y.val ∧ y.val < cP τ (φ r) + cM σ r),
      (ΓInv y).val = cP σ r + ((γOf r).symm ⟨y.val - cP τ (φ r), by omega⟩).val := by
    intro y r hr _; subst hr; rfl
  have hΓ_reach : ∀ x : Fin n, (Graph.invGraph τ).Reach (φ (repσ x)) (ΓFun x) := by
    intro x
    let r := repσ x
    have hxr : (Graph.invGraph σ).Reach x r := hrep_reach x
    have hx_in : cP σ r ≤ x.val ∧ x.val < cP σ r + cM σ r := ((hcSpec σ r).2.2.1 x).mp (Graph.reach_symm hxr)
    have hv := hΓFun_val x r rfl hx_in
    have hme := hm_eq r
    have hlt := (γOf r ⟨x.val - cP σ r, by omega⟩).isLt
    exact ((hcSpec τ (φ r)).2.2.1 (ΓFun x)).mpr (by omega)
  have hΓ_rep : ∀ x : Fin n, repσ (φ.symm (ΓFun x)) = repσ x := by
    intro x
    have hr := (hreach_φ (repσ x) (φ.symm (ΓFun x))).mpr (by rw [apply_symm]; exact hΓ_reach x)
    exact (hrep_eq (repσ x) (φ.symm (ΓFun x)) hr).symm.trans (hrep_eq _ _ (Graph.reach_symm (hrep_reach x)))
  have hΓ_left : ∀ x : Fin n, ΓInv (ΓFun x) = x := by
    intro x
    let r := repσ x
    have hre : repσ (φ.symm (ΓFun x)) = r := hΓ_rep x
    have hxr : (Graph.invGraph σ).Reach x r := hrep_reach x
    have hx_in : cP σ r ≤ x.val ∧ x.val < cP σ r + cM σ r := ((hcSpec σ r).2.2.1 x).mp (Graph.reach_symm hxr)
    have hv := hΓFun_val x r rfl hx_in
    have hy_in : cP τ (φ r) ≤ (ΓFun x).val ∧ (ΓFun x).val < cP τ (φ r) + cM σ r := by
      have := (γOf r ⟨x.val - cP σ r, by omega⟩).isLt; omega
    apply Fin.ext
    rw [hΓInv_val (ΓFun x) r hre hy_in]
    have hsub : (⟨(ΓFun x).val - cP τ (φ r), by omega⟩ : Fin (cM σ r)) =
        γOf r ⟨x.val - cP σ r, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hsub, symm_apply]; dsimp only; omega
  have hΓ_right : ∀ y : Fin n, ΓFun (ΓInv y) = y := by
    intro y
    let r := repσ (φ.symm y)
    have h1 : (Graph.invGraph σ).Reach (φ.symm y) r := hrep_reach (φ.symm y)
    have h2 : (Graph.invGraph τ).Reach (φ r) y := by
      have := (hreach_φ r (φ.symm y)).mp (Graph.reach_symm h1); rwa [apply_symm] at this
    have hy_in : cP τ (φ r) ≤ y.val ∧ y.val < cP τ (φ r) + cM σ r := by
      have := ((hcSpec τ (φ r)).2.2.1 y).mp h2; have := hm_eq r; omega
    have hvi := hΓInv_val y r rfl hy_in
    have hx_in : cP σ r ≤ (ΓInv y).val ∧ (ΓInv y).val < cP σ r + cM σ r := by
      have := ((γOf r).symm ⟨y.val - cP τ (φ r), by omega⟩).isLt; omega
    have hinv_reach : (Graph.invGraph σ).Reach r (ΓInv y) := ((hcSpec σ r).2.2.1 (ΓInv y)).mpr hx_in
    have hre : repσ (ΓInv y) = r :=
      (hrep_eq r (ΓInv y) hinv_reach).symm.trans (hrep_eq _ _ (Graph.reach_symm h1))
    apply Fin.ext
    rw [hΓFun_val (ΓInv y) r hre hx_in]
    have hsub : (⟨(ΓInv y).val - cP σ r, by omega⟩ : Fin (cM σ r)) =
        (γOf r).symm ⟨y.val - cP τ (φ r), by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hsub, apply_symm]; dsimp only; omega
  refine ⟨⟨ΓFun, ΓInv, hΓ_left, hΓ_right⟩, fun x => ?_⟩
  change τ (ΓFun x) = ΓFun (σ x)
  let r := repσ x
  have hblkA : IsBlock σ (cP σ r) (cP σ r) (cM σ r) := (hcSpec σ r).2.2.2
  have hblkB : IsBlock τ (cP τ (φ r)) (cP τ (φ r)) (cM σ r) := by
    have h := (hcSpec τ (φ r)).2.2.2; rwa [← hm_eq r] at h
  have hxr : (Graph.invGraph σ).Reach x r := hrep_reach x
  have hx_in : cP σ r ≤ x.val ∧ x.val < cP σ r + cM σ r := ((hcSpec σ r).2.2.1 x).mp (Graph.reach_symm hxr)
  have hσx_in : cP σ r ≤ (σ x).val ∧ (σ x).val < cP σ r + cM σ r := (hblkA.2.2 x).mp hx_in
  have hσx_reach : (Graph.invGraph σ).Reach r (σ x) := ((hcSpec σ r).2.2.1 (σ x)).mpr hσx_in
  have hre_σx : repσ (σ x) = r :=
    (hrep_eq r (σ x) hσx_reach).symm.trans (hrep_eq _ _ (Graph.reach_symm hxr))
  let i : Fin (cM σ r) := ⟨x.val - cP σ r, by omega⟩
  have hσx_val : (σ x).val = cP σ r + (restrictBlock σ hblkA i).val := by
    have hxmk : (⟨cP σ r + i.val, by have := hblkA.1; have := i.isLt; omega⟩ : Fin n) = x := by
      apply Fin.ext; dsimp only [i]; omega
    rw [← hxmk, restrictBlock_val hblkA i]
  apply Fin.ext
  have hΓx_eq : ΓFun x = ⟨cP τ (φ r) + (γOf r i).val, by have := hblkB.1; have := (γOf r i).isLt; omega⟩ := by
    apply Fin.ext; exact hΓFun_val x r rfl hx_in
  have hLHS : (τ (ΓFun x)).val = cP τ (φ r) + (restrictBlock τ hblkB (γOf r i)).val := by
    rw [hΓx_eq]; exact restrictBlock_val hblkB (γOf r i)
  rw [hLHS, hγOf r i, hΓFun_val (σ x) r hre_σx hσx_in]
  have harg : (⟨(σ x).val - cP σ r, by omega⟩ : Fin (cM σ r)) = restrictBlock σ hblkA i := by
    apply Fin.ext; dsimp only; omega
  rw [harg]

/-! ### Part 4: Case 2 — Co-Components (Skew-Sum Root) & Classification in `Av(3421, 4312)` -/

/-- Reverse of `σ` (`i ↦ σ (rev n i)`), whose inversion graph is isomorphic to `(invGraph σ).compl`. -/
def permRev {n : Nat} (σ : Perm n) : Perm n :=
  Perm.comp σ (rev n)

theorem compl_adj_eq_permRev {n : Nat} (σ : Perm n) (i j : Fin n) :
    (Graph.invGraph σ).compl.adj i j = (permRev σ).invAdj (rev n i) (rev n j) := by
  by_cases hij : i = j
  · subst hij
    have h1 := (Graph.invGraph σ).compl.irrefl i
    have h2 := (Graph.invGraph (permRev σ)).irrefl (rev n i)
    exact h1.trans h2.symm
  · apply Bool.eq_iff_iff.mpr
    rw [Graph.compl_adj_iff (Graph.invGraph σ) hij]
    change σ.invAdj i j = false ↔ (permRev σ).invAdj (rev n i) (rev n j) = true
    simp only [invAdj, permRev, Perm.comp, rev_rev, rev_lt_iff, decide_eq_false_iff_not, decide_eq_true_eq]
    have hne_p : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hne_v : (σ i).val ≠ (σ j).val := fun h => hij (σ.injective (Fin.ext h))
    simp only [Fin.lt_def]
    omega

/-- Any connected component of `(invGraph σ).compl` (co-component) is a contiguous interval `[p, p + m)`
    mapping bijectively onto the anti-diagonal interval `[n - p - m, n - p)`! -/
theorem coComp_isBlock {n : Nat} (σ : Perm n) (x : Fin n) :
    ∃ (p m : Nat), 0 < m ∧ p + m ≤ n ∧
      (∀ z : Fin n, (Graph.invGraph σ).compl.Reach x z ↔ p ≤ z.val ∧ z.val < p + m) ∧
      IsBlock σ p (n - (p + m)) m := by
  have hreach_rev : ∀ u v : Fin n,
      (Graph.invGraph σ).compl.Reach u v ↔ (Graph.invGraph (permRev σ)).Reach (rev n u) (rev n v) := by
    intro u v
    constructor
    · intro hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih =>
        apply Graph.Reach.step ih
        change (permRev σ).invAdj _ _ = true
        rw [← compl_adj_eq_permRev]; exact hadj
    · intro hr
      have hback : ∀ a b, (Graph.invGraph (permRev σ)).Reach a b →
          (Graph.invGraph σ).compl.Reach (rev n a) (rev n b) := by
        intro a b h; induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih =>
          apply Graph.Reach.step ih
          rw [compl_adj_eq_permRev, rev_rev, rev_rev]; exact hadj
      simpa [rev_rev] using hback (rev n u) (rev n v) hr
  rcases connComp_isBlock (permRev σ) (rev n x) with ⟨q, m, hm_pos, hqm_le, hq_iff, hq_blk⟩
  let p := n - (q + m)
  have hpm_le : p + m ≤ n := by omega
  refine ⟨p, m, hm_pos, hpm_le, ?_, hpm_le, by omega, ?_⟩
  · intro z
    rw [hreach_rev x z, hq_iff (rev n z)]
    have hz := z.isLt
    simp only [rev]
    omega
  · intro z
    have h1 := hq_blk.2.2 (rev n z)
    simp only [permRev, Perm.comp, rev_rev] at h1
    have hz := z.isLt
    simp only [rev] at h1
    omega

/-- **Case 2**: If `(invGraph σ).compl` is disconnected, then `InClass σ`, `InClass τ`, `GraphIso σ τ`,
    and the strong IH imply `Conjugate σ τ`! -/
theorem case2_coDisconnected {n : Nat} {σ τ : Perm n}
    (hσ : InClass σ) (hτ : InClass τ) (hiso : GraphIso σ τ)
    (hcodisc : ¬ Graph.IsConnected (Graph.invGraph σ).compl)
    (ih : ∀ m, m < n → ∀ A B : Perm m, InClass A → InClass B → GraphIso A B → Conjugate A B) :
    Conjugate σ τ := by
  classical
  rcases hiso with ⟨φ, hφ⟩
  -- `φ` is also a graph isomorphism of complements!
  have hφ_compl : ∀ u v : Fin n,
      (Graph.invGraph σ).compl.adj u v = (Graph.invGraph τ).compl.adj (φ u) (φ v) := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [(Graph.invGraph σ).compl.irrefl, (Graph.invGraph τ).compl.irrefl]
    · have hne : φ u ≠ φ v := fun h => huv (φ.injective h)
      simp only [Graph.compl, huv, hne, ↓reduceIte]
      change (!(σ.invAdj u v)) = (!(τ.invAdj (φ u) (φ v)))
      rw [hφ]
  have hcoreach_φ : ∀ x y, (Graph.invGraph σ).compl.Reach x y ↔
      (Graph.invGraph τ).compl.Reach (φ x) (φ y) := by
    intro x y
    constructor
    · intro hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih' => exact Graph.Reach.step ih' (by rw [← hφ_compl]; exact hadj)
    · intro hr
      have hback : ∀ u v, (Graph.invGraph τ).compl.Reach u v →
          (Graph.invGraph σ).compl.Reach (φ.symm u) (φ.symm v) := by
        intro u v h; induction h with
        | refl => exact Graph.Reach.refl _
        | step _ hadj ih' => exact Graph.Reach.step ih' (by rw [hφ_compl, apply_symm, apply_symm]; exact hadj)
      simpa [symm_apply] using hback (φ x) (φ y) hr
  -- Canonical co-component parameters `(kP, kM)` for any `P : Perm n` and `x : Fin n`:
  let kP (P : Perm n) (x : Fin n) : Nat := Classical.choose (coComp_isBlock P x)
  let kM (P : Perm n) (x : Fin n) : Nat := Classical.choose (Classical.choose_spec (coComp_isBlock P x))
  have hkSpec : ∀ (P : Perm n) (x : Fin n),
      0 < kM P x ∧ kP P x + kM P x ≤ n ∧
      (∀ z : Fin n, (Graph.invGraph P).compl.Reach x z ↔ kP P x ≤ z.val ∧ z.val < kP P x + kM P x) ∧
      IsBlock P (kP P x) (n - (kP P x + kM P x)) (kM P x) := fun P x =>
    Classical.choose_spec (Classical.choose_spec (coComp_isBlock P x))
  have hkEq : ∀ (P : Perm n) (x y : Fin n), (Graph.invGraph P).compl.Reach x y →
      kP P x = kP P y ∧ kM P x = kM P y := by
    intro P x y hxy
    have hx := hkSpec P x; have hy := hkSpec P y
    have hiff : ∀ z : Fin n, (kP P x ≤ z.val ∧ z.val < kP P x + kM P x) ↔
                             (kP P y ≤ z.val ∧ z.val < kP P y + kM P y) := fun z => by
      rw [← hx.2.2.1 z, ← hy.2.2.1 z]
      exact ⟨fun h => Graph.reach_trans (Graph.reach_symm hxy) h, fun h => Graph.reach_trans hxy h⟩
    have h1 := (hiff ⟨kP P x, by omega⟩).mp (by dsimp only; omega)
    have h2 := (hiff ⟨kP P y, by omega⟩).mpr (by dsimp only; omega)
    have h3 := (hiff ⟨kP P x + kM P x - 1, by omega⟩).mp (by dsimp only; omega)
    have h4 := (hiff ⟨kP P y + kM P y - 1, by omega⟩).mpr (by dsimp only; omega)
    dsimp only at h1 h2 h3 h4; omega
  have hkm_eq : ∀ x : Fin n, kM σ x = kM τ (φ x) := by
    intro x
    have hx := hkSpec σ x; have hφx := hkSpec τ (φ x)
    have hcnt : finCount (fun z : Fin n => decide ((Graph.invGraph σ).compl.Reach x z)) =
                finCount (fun z : Fin n => decide ((Graph.invGraph τ).compl.Reach (φ x) z)) :=
      finCount_eq_of_bij _ _ φ φ.symm
        (fun z hz => ⟨by simp only [decide_eq_true_eq] at hz ⊢; exact (hcoreach_φ x z).mp hz, symm_apply φ z⟩)
        (fun z hz => ⟨by simp only [decide_eq_true_eq] at hz ⊢; exact (hcoreach_φ x (φ.symm z)).mpr (by rw [apply_symm]; exact hz), apply_symm φ z⟩)
    have hcnt_interval : ∀ (p m : Nat), p + m ≤ n →
        finCount (fun z : Fin n => decide (p ≤ z.val ∧ z.val < p + m)) = m := by
      intro p m hpm
      have hsp : ∀ z : Fin n, decide (z.val < p + m) = (decide (z.val < p) || decide (p ≤ z.val ∧ z.val < p + m)) := by
        intro z; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have htot := finCount_lt (m := n) (p + m) hpm
      rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
      · rw [finCount_lt (m := n) p (by omega)] at htot; omega
      · intro z ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
    have h1 : finCount (fun z : Fin n => decide ((Graph.invGraph σ).compl.Reach x z)) = kM σ x := by
      rw [finCount_congr _ (fun z : Fin n => decide (kP σ x ≤ z.val ∧ z.val < kP σ x + kM σ x))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact hx.2.2.1 z)]
      exact hcnt_interval _ _ hx.2.1
    have h2 : finCount (fun z : Fin n => decide ((Graph.invGraph τ).compl.Reach (φ x) z)) = kM τ (φ x) := by
      rw [finCount_congr _ (fun z : Fin n => decide (kP τ (φ x) ≤ z.val ∧ z.val < kP τ (φ x) + kM τ (φ x)))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact hφx.2.2.1 z)]
      exact hcnt_interval _ _ hφx.2.1
    omega
  -- Helper: Every co-component of size `≥ 2` contains a `12` pattern (`a < b`, `P a < P b`)!
  have hco_has12 : ∀ (P : Perm n) (x : Fin n), 2 ≤ kM P x →
      ∃ a b : Fin n, kP P x ≤ a.val ∧ a < b ∧ b.val < kP P x + kM P x ∧ P a < P b := by
    intro P x hm2
    have hx := hkSpec P x
    let u : Fin n := ⟨kP P x, by omega⟩
    let v : Fin n := ⟨kP P x + 1, by omega⟩
    have hu_in : (Graph.invGraph P).compl.Reach x u := (hx.2.2.1 u).mpr (by dsimp only [u]; omega)
    have hv_in : (Graph.invGraph P).compl.Reach x v := (hx.2.2.1 v).mpr (by dsimp only [v]; omega)
    have huv_r : (Graph.invGraph P).compl.Reach u v := Graph.reach_trans (Graph.reach_symm hu_in) hv_in
    -- A path in `(invGraph P).compl` from `u` to `v ≠ u` MUST contain at least one edge `(w1, w2)` inside `x`'s co-component!
    have hpath : ∀ a b : Fin n, (Graph.invGraph P).compl.Reach a b → a ≠ b →
        ∃ w : Fin n, (Graph.invGraph P).compl.Reach a w ∧ (Graph.invGraph P).compl.adj w b = true := by
      intro a b h hne
      cases h with
      | refl => exact absurd rfl hne
      | step h1 h2 => exact ⟨_, h1, h2⟩
    have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
    rcases hpath u v huv_r hne_uv with ⟨w, hruw, hadj⟩
    have hex_edge : ∃ w1 w2 : Fin n, (Graph.invGraph P).compl.Reach x w1 ∧
        (Graph.invGraph P).compl.Reach x w2 ∧ (Graph.invGraph P).compl.adj w1 w2 = true :=
      ⟨w, v, Graph.reach_trans hu_in hruw, hv_in, hadj⟩
    rcases hex_edge with ⟨w1, w2, hw1, hw2, hadj⟩
    have hw1_b := (hx.2.2.1 w1).mp hw1
    have hw2_b := (hx.2.2.1 w2).mp hw2
    have hne : w1 ≠ w2 := (Graph.invGraph P).compl.adj_ne hadj
    have hno_inv : P.invAdj w1 w2 = false := (Graph.compl_adj_iff (Graph.invGraph P) hne).mp hadj
    simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hno_inv
    have hne_p : w1.val ≠ w2.val := fun h => hne (Fin.ext h)
    have hne_v : (P w1).val ≠ (P w2).val := fun h => hne (P.injective (Fin.ext h))
    by_cases h12 : w1.val < w2.val
    · exact ⟨w1, w2, hw1_b.1, by simp only [Fin.lt_def]; exact h12, hw2_b.2, by simp only [Fin.lt_def]; omega⟩
    · exact ⟨w2, w1, hw2_b.1, by simp only [Fin.lt_def]; omega, hw1_b.2, by simp only [Fin.lt_def]; omega⟩
  -- Helper: For any `P : Perm n` and distinct co-components (`kP P x < kP P y`), every `u ∈ comp(x)` and `v ∈ comp(y)` satisfy `u < v` and `P v < P u`!
  have hco_order : ∀ (P : Perm n) (x y u v : Fin n),
      kP P x < kP P y →
      kP P x ≤ u.val → u.val < kP P x + kM P x →
      kP P y ≤ v.val → v.val < kP P y + kM P y →
      u < v ∧ P v < P u := by
    intro P x y u v hxy hu1 hu2 hv1 hv2
    have hx := hkSpec P x; have hy := hkSpec P y
    have hdisj : kP P x + kM P x ≤ kP P y := by
      apply Classical.byContradiction
      intro hgt
      have hmem : (Graph.invGraph P).compl.Reach x ⟨kP P y, by omega⟩ :=
        (hx.2.2.1 ⟨kP P y, by omega⟩).mpr (by dsimp only; omega)
      have hy0 : (Graph.invGraph P).compl.Reach y ⟨kP P y, by omega⟩ :=
        (hy.2.2.1 ⟨kP P y, by omega⟩).mpr (by dsimp only; omega)
      have heq := (hkEq P x y (Graph.reach_trans hmem (Graph.reach_symm hy0))).1
      omega
    have hu_v := (hx.2.2.2.2.2 u).mp ⟨hu1, hu2⟩
    have hv_v := (hy.2.2.2.2.2 v).mp ⟨hv1, hv2⟩
    simp only [Fin.lt_def]
    omega
  -- Helper: EVERY co-component of `σ` has size `< n` (since `hcodisc`)!
  have hkm_lt : ∀ x : Fin n, kM σ x < n := by
    intro x
    have hx := hkSpec σ x
    apply Classical.byContradiction
    intro hge
    apply hcodisc
    intro u v
    have hxu : (Graph.invGraph σ).compl.Reach x u := (hx.2.2.1 u).mpr (by have := u.isLt; omega)
    have hxv : (Graph.invGraph σ).compl.Reach x v := (hx.2.2.1 v).mpr (by have := v.isLt; omega)
    exact Graph.reach_trans (Graph.reach_symm hxu) hxv
  -- Case split on how many co-components of `σ` have size `≥ 2`!
  by_cases hnone : ∀ x : Fin n, kM σ x = 1
  · -- **Subcase 2A**: All co-components have size 1 → `σ = rev n = τ`!
    have hσ_dec : ∀ i j : Fin n, i < j → σ j < σ i := by
      intro i j hij
      have hi := hkSpec σ i; have hj := hkSpec σ j
      have hmi := hnone i; have hmj := hnone j
      have hi_in : kP σ i ≤ i.val ∧ i.val < kP σ i + kM σ i := (hi.2.2.1 i).mp (Graph.Reach.refl i)
      have hj_in : kP σ j ≤ j.val ∧ j.val < kP σ j + kM σ j := (hj.2.2.1 j).mp (Graph.Reach.refl j)
      have hlt : kP σ i < kP σ j := by simp only [Fin.lt_def] at hij; omega
      exact (hco_order σ i j i j hlt hi_in.1 hi_in.2 hj_in.1 hj_in.2).2
    have hσ_eq_τ : σ = τ := perm_eq_of_monotone_graphIso ⟨φ, hφ⟩ (Or.inr hσ_dec)
    rw [hσ_eq_τ]; exact conjugate_refl τ
  · -- At least one co-component `x0` of `σ` has size `≥ 2`!
    have hex1 : ∃ x0 : Fin n, 2 ≤ kM σ x0 := by
      apply Classical.byContradiction
      intro hno
      apply hnone
      intro x
      have hpos := (hkSpec σ x).1
      have hnot : ¬ (2 ≤ kM σ x) := fun h => hno ⟨x, h⟩
      omega
    rcases hex1 with ⟨x0, hx0_ge2⟩
    by_cases htwo : ∃ x1 : Fin n, 2 ≤ kM σ x1 ∧ kP σ x1 ≠ kP σ x0
    · -- **Subcase 2B**: Two distinct co-components of size `≥ 2`!
      -- Both `σ` and `τ` must be `I_a ⊖ I_b` (or `I_b ⊖ I_a = (I_a ⊖ I_b).symm`)!
      rcases htwo with ⟨x1, hx1_ge2, hx1_ne⟩
      -- Helper: any `P ∈ InClass` with two distinct co-components `y0, y1` of size `≥ 2`
      -- (ordered `kP P y0 < kP P y1`) satisfies `kP P y0 = 0`, `kP P y1 = kM P y0`,
      -- `kM P y0 + kM P y1 = n`, and `P` is strictly increasing on both blocks!
      have h2B_struct : ∀ (P : Perm n), InClass P → ∀ y0 y1 : Fin n,
          2 ≤ kM P y0 → 2 ≤ kM P y1 → kP P y0 < kP P y1 →
          kP P y0 = 0 ∧ kP P y1 = kM P y0 ∧ kM P y0 + kM P y1 = n ∧
          (∀ i : Fin n,
            (i.val < kM P y0 → (P i).val = kM P y1 + i.val) ∧
            (kM P y0 ≤ i.val → (P i).val = i.val - kM P y0)) := by
        intro P hP y0 y1 hm0 hm1 h01
        have h0 := hkSpec P y0; have h1 := hkSpec P y1
        rcases hco_has12 P y0 hm0 with ⟨a0, b0, ha0, hab0, hb0, hPab0⟩
        rcases hco_has12 P y1 hm1 with ⟨a1, b1, ha1, hab1, hb1, hPab1⟩
        have hdisj : kP P y0 + kM P y0 ≤ kP P y1 := by
          apply Classical.byContradiction; intro hgt
          have hmem := (h0.2.2.1 ⟨kP P y1, by omega⟩).mpr (by dsimp only; omega)
          have hmem1 := (h1.2.2.1 ⟨kP P y1, by omega⟩).mpr (by dsimp only; omega)
          have := (hkEq P y0 y1 (Graph.reach_trans hmem (Graph.reach_symm hmem1))).1; omega
        -- No third co-component exists!
        have hno_before : kP P y0 = 0 := by
          apply Classical.byContradiction; intro hne
          let z : Fin n := ⟨0, by omega⟩
          have hz_v : z.val = 0 := rfl
          have hz := hkSpec P z
          have hz_in : kP P z ≤ z.val ∧ z.val < kP P z + kM P z := (hz.2.2.1 z).mp (Graph.Reach.refl z)
          have hkz0 : kP P z < kP P y0 := by omega
          have hza0 := hco_order P z y0 z a0 hkz0 hz_in.1 hz_in.2 ha0 (by simp only [Fin.lt_def] at hab0; omega)
          have ha0a1 := hco_order P y0 y1 a0 a1 h01 ha0 (by simp only [Fin.lt_def] at hab0; omega) ha1 (by simp only [Fin.lt_def] at hab1; omega)
          have ha0b1 := hco_order P y0 y1 a0 b1 h01 ha0 (by simp only [Fin.lt_def] at hab0; omega) (by simp only [Fin.lt_def] at hab1; omega) hb1
          exact hP.2 ⟨z, a0, a1, b1, hza0.1, ha0a1.1, hab1, hPab1, ha0b1.2, hza0.2⟩
        have hno_mid : kP P y0 + kM P y0 = kP P y1 := by
          apply Classical.byContradiction; intro hne
          let z : Fin n := ⟨kP P y0 + kM P y0, by omega⟩
          have hz_v : z.val = kP P y0 + kM P y0 := rfl
          have hz := hkSpec P z
          have hz_in : kP P z ≤ z.val ∧ z.val < kP P z + kM P z := (hz.2.2.1 z).mp (Graph.Reach.refl z)
          have hkz_gt : kP P y0 < kP P z := by
            apply Classical.byContradiction; intro hle
            by_cases heq : kP P z = kP P y0
            · have hm_eq' : kM P z = kM P y0 := (hkEq P z y0 (Graph.reach_trans
                ((hz.2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))
                (Graph.reach_symm ((h0.2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))))).2
              omega
            · have hlt : kP P z < kP P y0 := by omega
              have hdisj' := (hco_order P z y0 z a0 hlt hz_in.1 hz_in.2 ha0 (by simp only [Fin.lt_def] at hab0; omega)).1
              simp only [Fin.lt_def] at hdisj'; omega
          have hkz_lt : kP P z < kP P y1 := by omega
          have ha0z := hco_order P y0 z a0 z hkz_gt ha0 (by simp only [Fin.lt_def] at hab0; omega) hz_in.1 hz_in.2
          have hza1 := hco_order P z y1 z a1 hkz_lt hz_in.1 hz_in.2 ha1 (by simp only [Fin.lt_def] at hab1; omega)
          have hzb1 := hco_order P z y1 z b1 hkz_lt hz_in.1 hz_in.2 (by simp only [Fin.lt_def] at hab1; omega) hb1
          exact hP.2 ⟨a0, z, a1, b1, ha0z.1, hza1.1, hab1, hPab1, hzb1.2, ha0z.2⟩
        have hno_after : kP P y1 + kM P y1 = n := by
          apply Classical.byContradiction; intro hne
          let z : Fin n := ⟨kP P y1 + kM P y1, by omega⟩
          have hz_v : z.val = kP P y1 + kM P y1 := rfl
          have hz := hkSpec P z
          have hz_in : kP P z ≤ z.val ∧ z.val < kP P z + kM P z := (hz.2.2.1 z).mp (Graph.Reach.refl z)
          have hkz_gt : kP P y1 < kP P z := by
            apply Classical.byContradiction; intro hle
            by_cases heq : kP P z = kP P y1
            · have hm_eq' : kM P z = kM P y1 := (hkEq P z y1 (Graph.reach_trans
                ((hz.2.2.1 ⟨kP P y1, by omega⟩).mpr (by dsimp only; omega))
                (Graph.reach_symm ((h1.2.2.1 ⟨kP P y1, by omega⟩).mpr (by dsimp only; omega))))).2
              omega
            · have hlt : kP P z < kP P y1 := by omega
              have hdisj' := (hco_order P z y1 z a1 hlt hz_in.1 hz_in.2 ha1 (by simp only [Fin.lt_def] at hab1; omega)).1
              simp only [Fin.lt_def] at hdisj'; omega
          have hb0a1 := hco_order P y0 y1 b0 a1 h01 (by simp only [Fin.lt_def] at hab0; omega) hb0 ha1 (by simp only [Fin.lt_def] at hab1; omega)
          have ha0a1 := hco_order P y0 y1 a0 a1 h01 ha0 (by simp only [Fin.lt_def] at hab0; omega) ha1 (by simp only [Fin.lt_def] at hab1; omega)
          have ha1z := hco_order P y1 z a1 z hkz_gt ha1 (by simp only [Fin.lt_def] at hab1; omega) hz_in.1 hz_in.2
          exact hP.1 ⟨a0, b0, a1, z, hab0, hb0a1.1, ha1z.1, ha1z.2, ha0a1.2, hPab0⟩
        -- Both blocks are strictly increasing (no `21` in block 0 else `4312`, no `21` in block 1 else `3421`)!
        have hblk0 : IsBlock P 0 (kM P y1) (kM P y0) := by
          have h := h0.2.2.2
          have hv0 : n - (kP P y0 + kM P y0) = kM P y1 := by omega
          rwa [hv0, hno_before] at h
        have hblk1 : IsBlock P (kM P y0) 0 (kM P y1) := by
          have h := h1.2.2.2
          have hp1 : kP P y1 = kM P y0 := by omega
          have hv1 : n - (kP P y1 + kM P y1) = 0 := by omega
          rwa [hv1, hp1] at h
        have hinc0 : ∀ i j : Fin (kM P y0), i < j → restrictBlock P hblk0 i < restrictBlock P hblk0 j := by
          intro i j hij
          apply Classical.byContradiction; intro hge
          have hlt : restrictBlock P hblk0 j < restrictBlock P hblk0 i := by
            have hne : (restrictBlock P hblk0 j).val ≠ (restrictBlock P hblk0 i).val := fun h => by
              have := congrArg Fin.val ((restrictBlock P hblk0).injective (Fin.ext h)); simp only [Fin.lt_def] at hij; omega
            simp only [Fin.lt_def] at hge ⊢; omega
          let u : Fin n := ⟨0 + i.val, by have := hblk0.1; have := i.isLt; omega⟩
          let v : Fin n := ⟨0 + j.val, by have := hblk0.1; have := j.isLt; omega⟩
          have hu : (P u).val = kM P y1 + (restrictBlock P hblk0 i).val := restrictBlock_val hblk0 i
          have hv : (P v).val = kM P y1 + (restrictBlock P hblk0 j).val := restrictBlock_val hblk0 j
          have hvb1 := hco_order P y0 y1 v b1 h01 (by dsimp only [v]; omega) (by dsimp only [v]; have := j.isLt; omega)
            (by simp only [Fin.lt_def] at hab1; omega) hb1
          have hva1 := hco_order P y0 y1 v a1 h01 (by dsimp only [v]; omega) (by dsimp only [v]; have := j.isLt; omega)
            ha1 (by simp only [Fin.lt_def] at hab1; omega)
          exact hP.2 ⟨u, v, a1, b1, by simp only [Fin.lt_def, u, v] at hij ⊢; omega, hva1.1, hab1,
            hPab1, hvb1.2, by simp only [Fin.lt_def] at hlt ⊢; omega⟩
        have hinc1 : ∀ i j : Fin (kM P y1), i < j → restrictBlock P hblk1 i < restrictBlock P hblk1 j := by
          intro i j hij
          apply Classical.byContradiction; intro hge
          have hlt : restrictBlock P hblk1 j < restrictBlock P hblk1 i := by
            have hne : (restrictBlock P hblk1 j).val ≠ (restrictBlock P hblk1 i).val := fun h => by
              have := congrArg Fin.val ((restrictBlock P hblk1).injective (Fin.ext h)); simp only [Fin.lt_def] at hij; omega
            simp only [Fin.lt_def] at hge ⊢; omega
          let u : Fin n := ⟨kM P y0 + i.val, by have := hblk1.1; have := i.isLt; omega⟩
          let v : Fin n := ⟨kM P y0 + j.val, by have := hblk1.1; have := j.isLt; omega⟩
          have hu : (P u).val = 0 + (restrictBlock P hblk1 i).val := restrictBlock_val hblk1 i
          have hv : (P v).val = 0 + (restrictBlock P hblk1 j).val := restrictBlock_val hblk1 j
          have hb0u := hco_order P y0 y1 b0 u h01 (by simp only [Fin.lt_def] at hab0; omega) hb0
            (by dsimp only [u]; omega) (by dsimp only [u]; have := i.isLt; omega)
          have ha0u := hco_order P y0 y1 a0 u h01 ha0 (by simp only [Fin.lt_def] at hab0; omega)
            (by dsimp only [u]; omega) (by dsimp only [u]; have := i.isLt; omega)
          exact hP.1 ⟨a0, b0, u, v, hab0, hb0u.1, by simp only [Fin.lt_def, u, v] at hij ⊢; omega,
            by simp only [Fin.lt_def] at hlt ⊢; omega, ha0u.2, hPab0⟩
        have hid0 := perm_eq_id_of_mono (restrictBlock P hblk0) hinc0
        have hid1 := perm_eq_id_of_mono (restrictBlock P hblk1) hinc1
        refine ⟨hno_before, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
        · have h := restrictBlock_val hblk0 ⟨i.val, hi⟩
          rw [hid0 ⟨i.val, hi⟩] at h
          have hmk : (⟨0 + i.val, by have := hblk0.1; omega⟩ : Fin n) = i := by apply Fin.ext; dsimp only; omega
          rw [hmk] at h; exact h
        · have h := restrictBlock_val hblk1 ⟨i.val - kM P y0, by have := i.isLt; omega⟩
          rw [hid1 ⟨i.val - kM P y0, by have := i.isLt; omega⟩] at h
          have hmk : (⟨kM P y0 + (i.val - kM P y0), by have := hblk1.1; have := i.isLt; omega⟩ : Fin n) = i := by
            apply Fin.ext; dsimp only; omega
          rw [hmk] at h; dsimp only at h; omega
      -- Order `x0, x1` as `u0, u1` with `kP σ u0 < kP σ u1`!
      have hex_ord : ∃ u0 u1 : Fin n, 2 ≤ kM σ u0 ∧ 2 ≤ kM σ u1 ∧ kP σ u0 < kP σ u1 := by
        by_cases hlt : kP σ x0 < kP σ x1
        · exact ⟨x0, x1, hx0_ge2, hx1_ge2, hlt⟩
        · exact ⟨x1, x0, hx1_ge2, hx0_ge2, by omega⟩
      rcases hex_ord with ⟨u0, u1, hu0_ge2, hu1_ge2, hu01⟩
      have hS := h2B_struct σ hσ u0 u1 hu0_ge2 hu1_ge2 hu01
      -- `φ u0` and `φ u1` lie in distinct co-components of `τ` of sizes `kM σ u0, kM σ u1 ≥ 2`!
      have hφ_ne : kP τ (φ u0) ≠ kP τ (φ u1) := by
        intro heq
        have h0 := hkSpec τ (φ u0); have h1 := hkSpec τ (φ u1)
        have hr0 := (h0.2.2.1 ⟨kP τ (φ u0), by omega⟩).mpr (by dsimp only; omega)
        have hr1 := (h1.2.2.1 ⟨kP τ (φ u0), by omega⟩).mpr (by dsimp only; omega)
        have hreach := (hcoreach_φ u0 u1).mpr (Graph.reach_trans hr0 (Graph.reach_symm hr1))
        have := (hkEq σ u0 u1 hreach).1; omega
      by_cases hτ_ord : kP τ (φ u0) < kP τ (φ u1)
      · have hT := h2B_struct τ hτ (φ u0) (φ u1) (by rw [← hkm_eq]; exact hu0_ge2) (by rw [← hkm_eq]; exact hu1_ge2) hτ_ord
        have hσ_eq_τ : σ = τ := by
          have hfun : ∀ i : Fin n, σ i = τ i := fun i => by
            apply Fin.ext
            have hm0 := hkm_eq u0; have hm1 := hkm_eq u1
            by_cases hi : i.val < kM σ u0
            · rw [(hS.2.2.2 i).1 hi, (hT.2.2.2 i).1 (by omega)]; omega
            · rw [(hS.2.2.2 i).2 (by omega), (hT.2.2.2 i).2 (by omega)]; omega
          cases σ with | mk f1 g1 l1 r1 =>
          cases τ with | mk f2 g2 l2 r2 =>
          have hfeq : f1 = f2 := funext hfun
          subst hfeq
          have hgeq : g1 = g2 := funext fun y => by
            have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
          subst hgeq; rfl
        rw [hσ_eq_τ]; exact conjugate_refl τ
      · have hτ_ord' : kP τ (φ u1) < kP τ (φ u0) := by omega
        have hT := h2B_struct τ hτ (φ u1) (φ u0) (by rw [← hkm_eq]; exact hu1_ge2) (by rw [← hkm_eq]; exact hu0_ge2) hτ_ord'
        have hσsymm_eq_τ : σ.symm = τ := by
          have hfun : ∀ y : Fin n, σ (τ y) = y := fun y => by
            apply Fin.ext
            have hm0 := hkm_eq u0; have hm1 := hkm_eq u1
            by_cases hy : y.val < kM σ u1
            · have hTy := (hT.2.2.2 y).1 (by omega)
              have hS2 := (hS.2.2.2 (τ y)).2 (by omega)
              omega
            · have hTy := (hT.2.2.2 y).2 (by omega)
              have hS1 := (hS.2.2.2 (τ y)).1 (by have := y.isLt; omega)
              omega
          have hfun2 : ∀ y : Fin n, σ.symm y = τ y := fun y => by
            have := congrArg σ.symm (hfun y); simpa [symm_apply] using this.symm
          cases hσs : σ.symm with | mk f1 g1 l1 r1 =>
          cases τ with | mk f2 g2 l2 r2 =>
          have hfeq : f1 = f2 := funext fun y => by
            have := hfun2 y; rw [hσs] at this; exact this
          subst hfeq
          have hgeq : g1 = g2 := funext fun y => by
            have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
          subst hgeq; rfl
        rw [← hσsymm_eq_τ]; exact conjugate_symm σ
    · -- **Subcase 2C**: `x0` is the UNIQUE co-component of `σ` of size `≥ 2`!
      -- Similarly `φ x0` is the UNIQUE co-component of `τ` of size `≥ 2`, with the SAME size `m = kM σ x0`!
      -- Helper: For any `P ∈ InClass` whose unique size-`≥ 2` co-component is `y0` (with `kM P y0 < n`),
      -- `kP P y0 ≤ 1` and `n - (kP P y0 + kM P y0) ≤ 1`!
      have h2C_bounds : ∀ (P : Perm n), InClass P → ∀ y0 : Fin n,
          2 ≤ kM P y0 → kM P y0 < n →
          (∀ z : Fin n, kP P z ≠ kP P y0 → kM P z = 1) →
          kP P y0 ≤ 1 ∧ n - (kP P y0 + kM P y0) ≤ 1 := by
        intro P hP y0 hm2 hmlt hall1
        rcases hco_has12 P y0 hm2 with ⟨a0, b0, ha0, hab0, hb0, hPab0⟩
        have h0 := hkSpec P y0
        constructor
        · apply Classical.byContradiction; intro hgt
          let z0 : Fin n := ⟨0, by omega⟩
          let z1 : Fin n := ⟨1, by omega⟩
          have hz0_v : z0.val = 0 := rfl
          have hz1_v : z1.val = 1 := rfl
          have hz0_in : kP P z0 ≤ z0.val ∧ z0.val < kP P z0 + kM P z0 :=
            ((hkSpec P z0).2.2.1 z0).mp (Graph.Reach.refl z0)
          have hz1_in : kP P z1 ≤ z1.val ∧ z1.val < kP P z1 + kM P z1 :=
            ((hkSpec P z1).2.2.1 z1).mp (Graph.Reach.refl z1)
          have hkz0_ne : kP P z0 ≠ kP P y0 := by omega
          have hkz1_ne : kP P z1 ≠ kP P y0 := by omega
          have hm_z0 := hall1 z0 hkz0_ne; have hm_z1 := hall1 z1 hkz1_ne
          have h01 := hco_order P z0 z1 z0 z1 (by omega) hz0_in.1 hz0_in.2 hz1_in.1 hz1_in.2
          have h1a := hco_order P z1 y0 z1 a0 (by omega) hz1_in.1 hz1_in.2 ha0 (by simp only [Fin.lt_def] at hab0; omega)
          have h1b := hco_order P z1 y0 z1 b0 (by omega) hz1_in.1 hz1_in.2 (by simp only [Fin.lt_def] at hab0; omega) hb0
          exact hP.2 ⟨z0, z1, a0, b0, h01.1, h1a.1, hab0, hPab0, h1b.2, h01.2⟩
        · apply Classical.byContradiction; intro hgt
          let z0 : Fin n := ⟨kP P y0 + kM P y0, by omega⟩
          let z1 : Fin n := ⟨kP P y0 + kM P y0 + 1, by omega⟩
          have hz0_v : z0.val = kP P y0 + kM P y0 := rfl
          have hz1_v : z1.val = kP P y0 + kM P y0 + 1 := rfl
          have hz0_in : kP P z0 ≤ z0.val ∧ z0.val < kP P z0 + kM P z0 :=
            ((hkSpec P z0).2.2.1 z0).mp (Graph.Reach.refl z0)
          have hz1_in : kP P z1 ≤ z1.val ∧ z1.val < kP P z1 + kM P z1 :=
            ((hkSpec P z1).2.2.1 z1).mp (Graph.Reach.refl z1)
          have hkz0_ne : kP P z0 ≠ kP P y0 := fun h => by
            have hme := (hkEq P z0 y0 (Graph.reach_trans
              (((hkSpec P z0).2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))
              (Graph.reach_symm ((h0.2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))))).2
            omega
          have hkz1_ne : kP P z1 ≠ kP P y0 := fun h => by
            have hme := (hkEq P z1 y0 (Graph.reach_trans
              (((hkSpec P z1).2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))
              (Graph.reach_symm ((h0.2.2.1 ⟨kP P y0, by omega⟩).mpr (by dsimp only; omega))))).2
            omega
          have hm_z0 := hall1 z0 hkz0_ne; have hm_z1 := hall1 z1 hkz1_ne
          have h01 := hco_order P z0 z1 z0 z1 (by omega) hz0_in.1 hz0_in.2 hz1_in.1 hz1_in.2
          have hbz0 := hco_order P y0 z0 b0 z0 (by omega) (by simp only [Fin.lt_def] at hab0; omega) hb0 hz0_in.1 hz0_in.2
          have haz0 := hco_order P y0 z0 a0 z0 (by omega) ha0 (by simp only [Fin.lt_def] at hab0; omega) hz0_in.1 hz0_in.2
          exact hP.1 ⟨a0, b0, z0, z1, hab0, hbz0.1, h01.1, h01.2, haz0.2, hPab0⟩
      have hall1_σ : ∀ z : Fin n, kP σ z ≠ kP σ x0 → kM σ z = 1 := fun z hne => by
        have hpos := (hkSpec σ z).1
        have hnot : ¬ (2 ≤ kM σ z) := fun h => htwo ⟨z, h, hne⟩
        omega
      have hall1_τ : ∀ z : Fin n, kP τ z ≠ kP τ (φ x0) → kM τ z = 1 := fun z hne => by
        have h1 : kP σ (φ.symm z) ≠ kP σ x0 := fun heq => by
          have h0 := hkSpec σ x0; have hz := hkSpec σ (φ.symm z)
          have hr0 := (h0.2.2.1 ⟨kP σ x0, by omega⟩).mpr (by dsimp only; omega)
          have hrz := (hz.2.2.1 ⟨kP σ x0, by omega⟩).mpr (by dsimp only; omega)
          have htr := (hcoreach_φ (φ.symm z) x0).mp (Graph.reach_trans hrz (Graph.reach_symm hr0))
          rw [apply_symm] at htr
          exact hne (hkEq τ z (φ x0) htr).1
        have h2 := hall1_σ (φ.symm z) h1
        have h3 := hkm_eq (φ.symm z); rw [apply_symm] at h3; omega
      have hBσ := h2C_bounds σ hσ x0 hx0_ge2 (hkm_lt x0) hall1_σ
      have hBτ := h2C_bounds τ hτ (φ x0) (by rw [← hkm_eq]; exact hx0_ge2) (by rw [← hkm_eq]; exact hkm_lt x0) hall1_τ
      let m := kM σ x0
      have hm_eq0 : kM τ (φ x0) = m := (hkm_eq x0).symm
      -- `φ` maps `x0`'s co-component bijectively onto `(φ x0)`'s co-component, so `restrictBlock σ` ≅ `restrictBlock τ`!
      have hblk_iso : ∀ (pσ vσ pτ vτ : Nat) (hblkσ : IsBlock σ pσ vσ m) (hblkτ : IsBlock τ pτ vτ m),
          pσ = kP σ x0 → pτ = kP τ (φ x0) →
          GraphIso (restrictBlock σ hblkσ) (restrictBlock τ hblkτ) := by
        intro pσ vσ pτ vτ hblkσ hblkτ hpσ hpτ
        have hφ_in : ∀ i : Fin m, pτ ≤ (φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩).val ∧
            (φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩).val < pτ + m := by
          intro i
          have hr := ((hkSpec σ x0).2.2.1 ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩).mpr
            (by dsimp only; have := i.isLt; omega)
          have h := ((hkSpec τ (φ x0)).2.2.1 _).mp ((hcoreach_φ x0 _).mp hr)
          omega
        have hφinv_in : ∀ j : Fin m, pσ ≤ (φ.symm ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩).val ∧
            (φ.symm ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩).val < pσ + m := by
          intro j
          have hr := ((hkSpec τ (φ x0)).2.2.1 ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩).mpr
            (by dsimp only; have := j.isLt; omega)
          have h := ((hkSpec σ x0).2.2.1 _).mp ((hcoreach_φ x0 _).mpr (by rw [apply_symm]; exact hr))
          omega
        let ψ : Perm m := {
          toFun := fun i => ⟨(φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩).val - pτ, by have := hφ_in i; omega⟩
          invFun := fun j => ⟨(φ.symm ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩).val - pσ, by have := hφinv_in j; omega⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp only
            have h1 := hφ_in i
            have hmk : (⟨pτ + ((φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩).val - pτ), by omega⟩ : Fin n) =
                φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hmk, symm_apply]; dsimp only; omega
          right_inv := fun j => by
            apply Fin.ext; dsimp only
            have h1 := hφinv_in j
            have hmk : (⟨pσ + ((φ.symm ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩).val - pσ), by omega⟩ : Fin n) =
                φ.symm ⟨pτ + j.val, by have := hblkτ.1; have := j.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hmk, apply_symm]; dsimp only; omega
        }
        refine ⟨ψ, fun i j => ?_⟩
        rw [restrictBlock_invAdj hblkσ i j, restrictBlock_invAdj hblkτ (ψ i) (ψ j), hφ]
        have hmk1 : (⟨pτ + (ψ i).val, by have := hblkτ.1; have := (ψ i).isLt; omega⟩ : Fin n) =
            φ ⟨pσ + i.val, by have := hblkσ.1; have := i.isLt; omega⟩ := by
          apply Fin.ext; dsimp only [ψ]; have := hφ_in i; omega
        have hmk2 : (⟨pτ + (ψ j).val, by have := hblkτ.1; have := (ψ j).isLt; omega⟩ : Fin n) =
            φ ⟨pσ + j.val, by have := hblkσ.1; have := j.isLt; omega⟩ := by
          apply Fin.ext; dsimp only [ψ]; have := hφ_in j; omega
        rw [hmk1, hmk2]
      -- Now split on `n - m`: since `1 ≤ n - m ≤ 2`, either `n = m + 2` (Subcase 2C-i) or `n = m + 1` (Subcase 2C-ii)!
      have h0 := hkSpec σ x0; have h1 := hkSpec τ (φ x0)
      have hnm_le : n - m ≤ 2 := by omega
      have hnm_ge : 1 ≤ n - m := by have := hkm_lt x0; omega
      by_cases htwo_out : n = m + 2
      · -- **Subcase 2C-i**: `kP σ x0 = 1`, `kP τ (φ x0) = 1`, `σ = 1 ⊖ A ⊖ 1`, `τ = 1 ⊖ B ⊖ 1`!
        have hpσ : kP σ x0 = 1 := by omega
        have hpτ : kP τ (φ x0) = 1 := by omega
        have hblkσ : IsBlock σ 1 1 m := by
          have h := h0.2.2.2
          have hv : n - (kP σ x0 + kM σ x0) = 1 := by omega
          rwa [hv, hpσ] at h
        have hblkτ : IsBlock τ 1 1 m := by
          have h := h1.2.2.2
          have hv : n - (kP τ (φ x0) + kM τ (φ x0)) = 1 := by omega
          rwa [hv, hpτ, hm_eq0] at h
        have hconj_AB : Conjugate (restrictBlock σ hblkσ) (restrictBlock τ hblkτ) :=
          ih m (by omega) _ _ (restrictBlock_inClass hblkσ hσ) (restrictBlock_inClass hblkτ hτ)
            (hblk_iso 1 1 1 1 hblkσ hblkτ hpσ.symm hpτ.symm)
        have hrep_eq : replaceBlock σ hblkσ (restrictBlock τ hblkτ) = τ := by
          let z0 : Fin n := ⟨0, by omega⟩
          let zlast : Fin n := ⟨n - 1, by omega⟩
          have hz0_v : z0.val = 0 := rfl
          have hzlast_v : zlast.val = n - 1 := rfl
          have hσ0 : (σ z0).val = n - 1 := by
            have hz := hkSpec σ z0
            have hin : kP σ z0 ≤ z0.val ∧ z0.val < kP σ z0 + kM σ z0 := (hz.2.2.1 z0).mp (Graph.Reach.refl z0)
            have hne : kP σ z0 ≠ kP σ x0 := by omega
            have hm1 := hall1_σ z0 hne
            have hv := (hz.2.2.2.2.2 z0).mp hin
            omega
          have hτ0 : (τ z0).val = n - 1 := by
            have hz := hkSpec τ z0
            have hin : kP τ z0 ≤ z0.val ∧ z0.val < kP τ z0 + kM τ z0 := (hz.2.2.1 z0).mp (Graph.Reach.refl z0)
            have hne : kP τ z0 ≠ kP τ (φ x0) := by omega
            have hm1 := hall1_τ z0 hne
            have hv := (hz.2.2.2.2.2 z0).mp hin
            omega
          have hσlast : (σ zlast).val = 0 := by
            have hz := hkSpec σ zlast
            have hin : kP σ zlast ≤ zlast.val ∧ zlast.val < kP σ zlast + kM σ zlast := (hz.2.2.1 zlast).mp (Graph.Reach.refl zlast)
            have hne : kP σ zlast ≠ kP σ x0 := fun h => by
              have hme := (hkEq σ zlast x0 (Graph.reach_trans
                ((hz.2.2.1 ⟨kP σ x0, by omega⟩).mpr (by dsimp only; omega))
                (Graph.reach_symm ((h0.2.2.1 ⟨kP σ x0, by omega⟩).mpr (by dsimp only; omega))))).2
              omega
            have hm1 := hall1_σ zlast hne
            have hv := (hz.2.2.2.2.2 zlast).mp hin
            omega
          have hτlast : (τ zlast).val = 0 := by
            have hz := hkSpec τ zlast
            have hin : kP τ zlast ≤ zlast.val ∧ zlast.val < kP τ zlast + kM τ zlast := (hz.2.2.1 zlast).mp (Graph.Reach.refl zlast)
            have hne : kP τ zlast ≠ kP τ (φ x0) := fun h => by
              have hme := (hkEq τ zlast (φ x0) (Graph.reach_trans
                ((hz.2.2.1 ⟨kP τ (φ x0), by omega⟩).mpr (by dsimp only; omega))
                (Graph.reach_symm ((h1.2.2.1 ⟨kP τ (φ x0), by omega⟩).mpr (by dsimp only; omega))))).2
              omega
            have hm1 := hall1_τ zlast hne
            have hv := (hz.2.2.2.2.2 zlast).mp hin
            omega
          have hfun : ∀ x : Fin n, replaceBlock σ hblkσ (restrictBlock τ hblkτ) x = τ x := fun x => by
            by_cases hx : 1 ≤ x.val ∧ x.val < 1 + m
            · apply Fin.ext
              rw [replaceBlock_of_mem hblkσ _ hx]
              have h := restrictBlock_val hblkτ ⟨x.val - 1, by omega⟩
              have hmk : (⟨1 + (x.val - 1), by have := hblkτ.1; omega⟩ : Fin n) = x := by
                apply Fin.ext; dsimp only; omega
              rw [hmk] at h; exact h.symm
            · rw [replaceBlock_of_not_mem hblkσ _ hx]
              apply Fin.ext
              by_cases hx0 : x.val = 0
              · have hmk : x = z0 := Fin.ext hx0
                rw [hmk, hσ0, hτ0]
              · have hmk : x = zlast := Fin.ext (by have := x.isLt; omega)
                rw [hmk, hσlast, hτlast]
          cases hR : replaceBlock σ hblkσ (restrictBlock τ hblkτ) with | mk f1 g1 l1 r1 =>
          cases τ with | mk f2 g2 l2 r2 =>
          have hfeq : f1 = f2 := funext fun x => by have := hfun x; rw [hR] at this; exact this
          subst hfeq
          have hgeq : g1 = g2 := funext fun y => by
            have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
          subst hgeq; rfl
        rw [← hrep_eq]
        exact replaceBlock_conjugate_shift0 hblkσ hconj_AB
      · -- **Subcase 2C-ii**: `n = m + 1`! Each of `σ, τ` is either `A ⊖ 1` (`p = 0, v = 1`) or `1 ⊖ A` (`p = 1, v = 0`)!
        have hnm1 : n = m + 1 := by omega
        -- Normalize any `P ∈ {A ⊖ 1, 1 ⊖ A}` to `P' = A' ⊖ 1` (`IsBlock P' 0 1 m`), conjugate to `P` with `G_{A'} ≅ G_A`!
        have hnorm : ∀ (P : Perm n), InClass P → ∀ (p : Nat),
            (p = 0 ∨ p = 1) → ∀ (hblkP : IsBlock P p (1 - p) m),
            ∃ (P' : Perm n) (hblk' : IsBlock P' 0 1 m),
              Conjugate P P' ∧ InClass P' ∧
              GraphIso (restrictBlock P hblkP) (restrictBlock P' hblk') := by
          intro P hP p hp hblkP
          rcases hp with rfl | rfl
          · exact ⟨P, hblkP, conjugate_refl P, hP, graphIso_refl _⟩
          · have hblk' : IsBlock P.revComp 0 1 m := by
              refine ⟨by omega, by omega, fun x => ?_⟩
              have h := hblkP.2.2 (rev n x)
              simp only [revComp_apply, rev] at h ⊢
              have hx := x.isLt
              have hPval := (P (rev n x)).isLt
              omega
            refine ⟨P.revComp, hblk', conjugate_revComp P, inClass_revComp hP, ?_⟩
            -- `rev m` is a graph isomorphism between `restrictBlock P` and `restrictBlock P.revComp`!
            refine ⟨rev m, fun i j => ?_⟩
            rw [restrictBlock_invAdj hblkP i j, restrictBlock_invAdj hblk' (rev m i) (rev m j)]
            let ui : Fin n := ⟨1 + i.val, by have := hblkP.1; have := i.isLt; omega⟩
            let uj : Fin n := ⟨1 + j.val, by have := hblkP.1; have := j.isLt; omega⟩
            have h1 : (⟨0 + (rev m i).val, by have := hblk'.1; have := (rev m i).isLt; omega⟩ : Fin n) =
                rev n ui := by
              apply Fin.ext; simp only [rev, ui]; have := i.isLt; omega
            have h2 : (⟨0 + (rev m j).val, by have := hblk'.1; have := (rev m j).isLt; omega⟩ : Fin n) =
                rev n uj := by
              apply Fin.ext; simp only [rev, uj]; have := j.isLt; omega
            rw [h1, h2]
            change P.invAdj ui uj = P.revComp.invAdj (rev n ui) (rev n uj)
            simp only [invAdj, revComp_apply, rev_rev, rev_lt_iff]
            by_cases h : (ui < uj ∧ P uj < P ui) ∨ (uj < ui ∧ P ui < P uj)
            · have h' := Or.symm h; simp [h, h']
            · have h' : ¬ ((uj < ui ∧ P ui < P uj) ∨ (ui < uj ∧ P uj < P ui)) := fun hc => h (Or.symm hc)
              simp [h, h']
        have hblkσ_orig : IsBlock σ (kP σ x0) (1 - kP σ x0) m := by
          have h := h0.2.2.2; have hv : n - (kP σ x0 + kM σ x0) = 1 - kP σ x0 := by omega
          rwa [hv] at h
        have hblkτ_orig : IsBlock τ (kP τ (φ x0)) (1 - kP τ (φ x0)) m := by
          have h := h1.2.2.2; have hv : n - (kP τ (φ x0) + kM τ (φ x0)) = 1 - kP τ (φ x0) := by omega
          rwa [hv, hm_eq0] at h
        rcases hnorm σ hσ (kP σ x0) (by omega) hblkσ_orig with ⟨σ', hblkσ', hconjσ, hσ'_cls, hisoσ⟩
        rcases hnorm τ hτ (kP τ (φ x0)) (by omega) hblkτ_orig with ⟨τ', hblkτ', hconjτ, hτ'_cls, hisoτ⟩
        -- Both `A' = restrictBlock σ' hblkσ'` and `B' = restrictBlock τ' hblkτ'` lie in `Av(231, 4312)`!
        have hav231 : ∀ (P : Perm n) (hP : InClass P) (hblk : IsBlock P 0 1 m), Avoids231 (restrictBlock P hblk) := by
          intro P hP hblk
          rintro ⟨a, b, c, hab, hbc, hca, hab_v⟩
          apply hP.1
          have ha := restrictBlock_val hblk a
          have hb := restrictBlock_val hblk b
          have hc := restrictBlock_val hblk c
          have hlast : (P ⟨m, by omega⟩).val = 0 := by
            have hout : ¬ (1 ≤ (P ⟨m, by omega⟩).val ∧ (P ⟨m, by omega⟩).val < 1 + m) := fun h => by
              have := (hblk.2.2 ⟨m, by omega⟩).mpr h; dsimp only at this; omega
            have := (P ⟨m, by omega⟩).isLt; omega
          refine ⟨⟨0 + a.val, by have := hblk.1; have := a.isLt; omega⟩,
                  ⟨0 + b.val, by have := hblk.1; have := b.isLt; omega⟩,
                  ⟨0 + c.val, by have := hblk.1; have := c.isLt; omega⟩,
                  ⟨m, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (simp only [Fin.lt_def] at hab hbc hca hab_v ⊢; try have := c.isLt; omega)
        have hiso' : GraphIso (restrictBlock σ' hblkσ') (restrictBlock τ' hblkτ') :=
          graphIso_trans (graphIso_symm_rel hisoσ)
            (graphIso_trans (hblk_iso _ _ _ _ hblkσ_orig hblkτ_orig rfl rfl) hisoτ)
        have hsp : ShiftPlusEquiv (restrictBlock σ' hblkσ') (restrictBlock τ' hblkτ') :=
          av231_4312_shiftPlusEquiv
            (hav231 σ' hσ'_cls hblkσ') (restrictBlock_inClass hblkσ' hσ'_cls).2
            (hav231 τ' hτ'_cls hblkτ') (restrictBlock_inClass hblkτ' hτ'_cls).2
            hiso'
        have hrep_eq : replaceBlock σ' hblkσ' (restrictBlock τ' hblkτ') = τ' := by
          have hlast_eq : ∀ (P : Perm n) (hblk : IsBlock P 0 1 m), (P ⟨m, by omega⟩).val = 0 := by
            intro P hblk
            have hout : ¬ (1 ≤ (P ⟨m, by omega⟩).val ∧ (P ⟨m, by omega⟩).val < 1 + m) := fun h => by
              have := (hblk.2.2 ⟨m, by omega⟩).mpr h; dsimp only at this; omega
            have := (P ⟨m, by omega⟩).isLt; omega
          have hfun : ∀ x : Fin n, replaceBlock σ' hblkσ' (restrictBlock τ' hblkτ') x = τ' x := fun x => by
            by_cases hx : 0 ≤ x.val ∧ x.val < 0 + m
            · apply Fin.ext
              rw [replaceBlock_of_mem hblkσ' _ hx]
              have h := restrictBlock_val hblkτ' ⟨x.val - 0, by omega⟩
              have hmk : (⟨0 + (x.val - 0), by have := hblkτ'.1; omega⟩ : Fin n) = x := by
                apply Fin.ext; dsimp only; omega
              rw [hmk] at h; exact h.symm
            · rw [replaceBlock_of_not_mem hblkσ' _ hx]
              apply Fin.ext
              have hmk : x = ⟨m, by omega⟩ := Fin.ext (by dsimp only; have := x.isLt; omega)
              rw [hmk, hlast_eq σ' hblkσ', hlast_eq τ' hblkτ']
          cases hR : replaceBlock σ' hblkσ' (restrictBlock τ' hblkτ') with | mk f1 g1 l1 r1 =>
          cases τ' with | mk f2 g2 l2 r2 =>
          have hfeq : f1 = f2 := funext fun x => by have := hfun x; rw [hR] at this; exact this
          subst hfeq
          have hgeq : g1 = g2 := funext fun y => by
            have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
          subst hgeq; rfl
        have hconj' : Conjugate σ' τ' := by
          rw [← hrep_eq]
          exact replaceBlock_conjugate_shiftPlus hblkσ' hsp
        exact conjugate_trans hconjσ (conjugate_trans hconj' (conjugate_symm_rel hconjτ))

end Perm

end MTV
