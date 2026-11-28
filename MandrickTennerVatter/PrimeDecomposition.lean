import MandrickTennerVatter.BlockStructure

/-!
# PrimeDecomposition: Maximal Proper Modules, Prime Quotients, Miracle Lemma, and Case 3

This module establishes Case 3 of our proof of Mandrick–Tenner–Vatter Conjectures 8.3 & 8.5:
when both `invGraph σ` and `(invGraph σ).compl` are connected (`2 ≤ n`):
1. `maxMod_isBlock`: Every maximal proper module of `invGraph σ` is a contiguous interval block
   `[p, p + m) → [v, v + m)` with `0 < m < n`.
2. Quotient permutation `π ∈ S_k` (`k = finCount (isModStart σ)`) is prime (`Graph.IsPrime (Graph.invGraph π)`).
3. Symmetry reduction via `Graph.prime_perm_four_symmetries`: replacing `τ` by one of
   `{τ, τ.revComp, τ.symm, τ.revComp.symm}` aligns all `k` blocks identically (`p_i, v_i, m_i`
   identical in `σ` and `τ'`, with `G_{A_i} ≅ G_{B_i}`).
4. **Miracle Lemma**: For every non-monotone block `i`, `(finCount NW, finCount SE) ∈ {(1,1), (0,1), (1,0)}`,
   forcing `v_i - p_i ∈ {0, +1, -1}` and the corresponding shift equivalence (`Conjugate`, `ShiftPlusEquiv`,
   or `ShiftMinusEquiv`).
5. Block-by-block hybrid chaining proves `case3_primeQuotient : Conjugate σ τ`.
-/

namespace MTV

namespace Perm

/-! ### Part 1: Maximal Proper Modules of Connected + Co-Connected Permutation Graphs are Blocks -/

theorem maxMod_iff_of_iso {n : Nat} {G1 G2 : Graph n} {φ : Perm n}
    (hφ : ∀ i j, G1.adj i j = G2.adj (φ i) (φ j)) (x y : Fin n) :
    Graph.maxMod G1 x y ↔ Graph.maxMod G2 (φ x) (φ y) := by
  have hmod_fwd : ∀ M : Fin n → Prop, Graph.IsProperModule G1 M →
      Graph.IsProperModule G2 (fun z => M (φ.symm z)) := by
    intro M ⟨hmod, ⟨u, hu⟩, ⟨w, hw⟩⟩
    refine ⟨?_, ⟨φ u, by simpa [symm_apply] using hu⟩, ⟨φ w, by simpa [symm_apply] using hw⟩⟩
    intro a b c ha hb hc
    have h1 := hφ (φ.symm c) (φ.symm a)
    have h2 := hφ (φ.symm c) (φ.symm b)
    rw [apply_symm, apply_symm] at h1 h2
    rw [← h1, ← h2]
    exact hmod _ _ _ ha hb hc
  have hmod_bwd : ∀ M : Fin n → Prop, Graph.IsProperModule G2 M →
      Graph.IsProperModule G1 (fun z => M (φ z)) := by
    intro M ⟨hmod, ⟨u, hu⟩, ⟨w, hw⟩⟩
    refine ⟨?_, ⟨φ.symm u, by simpa [apply_symm] using hu⟩, ⟨φ.symm w, by simpa [apply_symm] using hw⟩⟩
    intro a b c ha hb hc
    rw [hφ c a, hφ c b]
    exact hmod _ _ _ ha hb hc
  constructor
  · rintro ⟨M, hM, hx, hy⟩
    exact ⟨fun z => M (φ.symm z), hmod_fwd M hM, by simpa [symm_apply] using hx, by simpa [symm_apply] using hy⟩
  · rintro ⟨M, hM, hx, hy⟩
    exact ⟨fun z => M (φ z), hmod_bwd M hM, hx, hy⟩

theorem maxMod_pos_contig {n : Nat} (σ : Perm n) (hn : 2 ≤ n)
    (hconn : Graph.IsConnected (Graph.invGraph σ))
    (hcconn : Graph.IsConnected (Graph.invGraph σ).compl)
    {x a y b : Fin n}
    (ha : Graph.maxMod (Graph.invGraph σ) x a)
    (hb : Graph.maxMod (Graph.invGraph σ) x b)
    (hay : a < y) (hyb : y < b) :
    Graph.maxMod (Graph.invGraph σ) x y := by
  let G := Graph.invGraph σ
  let M : Fin n → Prop := Graph.maxMod G x
  have hM : Graph.IsProperModule G M := Graph.maxMod_isProperModule hn hconn hcconn x
  have hxM : M x := Graph.maxMod_refl hn x
  apply Classical.byContradiction
  intro hny
  have hy_unif : ∀ u, M u → σ.invAdj y u = σ.invAdj y a := fun u hu => hM.1 u a y hu ha hny
  cases hya : σ.invAdj y a
  · -- Subcase 1: `y` is non-adjacent to all of `M`
    have hya_f : σ.invAdj y a = false := hya
    have hyb_f : σ.invAdj y b = false := (hy_unif b hb).trans hya
    have hσay : σ a < σ y := by
      have hne : (σ a).val ≠ (σ y).val := fun h => by
        have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at hay; omega
      simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hya_f hay ⊢; omega
    have hσyb : σ y < σ b := by
      have hne : (σ y).val ≠ (σ b).val := fun h => by
        have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at hyb; omega
      simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hyb_f hyb ⊢; omega
    let M' : Fin n → Prop := fun z =>
      M z ∨ ∃ u v : Fin n, M u ∧ M v ∧ u < z ∧ z < v ∧ σ u < σ z ∧ σ z < σ v
    have hM'y : M' y := Or.inr ⟨a, b, ha, hb, hay, hyb, hσay, hσyb⟩
    have hM'_mod : Graph.IsModule G M' := by
      have hstep : ∀ w z : Fin n, ¬ M' w → M' z → σ.invAdj w z = σ.invAdj w a := by
        intro w z hnw hz
        have hnwM : ¬ M w := fun h => hnw (Or.inl h)
        rcases hz with hzM | ⟨u, v, huM, hvM, huz, hzv, hσuz, hσzv⟩
        · exact hM.1 z a w hzM ha hnwM
        · have hwu : σ.invAdj w u = σ.invAdj w a := hM.1 u a w huM ha hnwM
          have hwv : σ.invAdj w v = σ.invAdj w a := hM.1 v a w hvM ha hnwM
          have hne_wu : w ≠ u := fun h => hnwM (h ▸ huM)
          have hne_wv : w ≠ v := fun h => hnwM (h ▸ hvM)
          have hne_wz : w ≠ z := fun h => hnw (h ▸ Or.inr ⟨u, v, huM, hvM, huz, hzv, hσuz, hσzv⟩)
          have hne_wp : w.val ≠ u.val := fun h => hne_wu (Fin.ext h)
          have hne_vq : w.val ≠ v.val := fun h => hne_wv (Fin.ext h)
          have hne_zp : w.val ≠ z.val := fun h => hne_wz (Fin.ext h)
          have hne_wuv : (σ w).val ≠ (σ u).val := fun h => hne_wu (σ.injective (Fin.ext h))
          have hne_wvv : (σ w).val ≠ (σ v).val := fun h => hne_wv (σ.injective (Fin.ext h))
          have hne_wzv : (σ w).val ≠ (σ z).val := fun h => hne_wz (σ.injective (Fin.ext h))
          cases hwa : σ.invAdj w a
          · rw [hwa] at hwu hwv
            simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hwu hwv huz hzv hσuz hσzv ⊢
            by_cases hw_lt_u : w.val < u.val
            · omega
            · by_cases hv_lt_w : v.val < w.val
              · omega
              · exfalso; apply hnw; right
                exact ⟨u, v, huM, hvM, by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
                  by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega⟩
          · rw [hwa] at hwu hwv
            simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hwu hwv huz hzv hσuz hσzv ⊢
            omega
      intro u v w hu hv hnw
      exact (hstep w u hnw hu).trans (hstep w v hnw hv).symm
    have hM'_prop : ∃ w : Fin n, ¬ M' w := by
      apply Classical.byContradiction
      intro hall
      have hcov : ∀ w : Fin n, M' w := fun w => Classical.byContradiction (fun h => hall ⟨w, h⟩)
      have hno_cross : ∀ u w : Fin n, M u → ¬ M w → σ.invAdj u w = false := by
        intro u w hu hnw
        rcases (hcov w).resolve_left hnw with ⟨p, q, hp, hq, hpw, hwq, hσpw, hσwq⟩
        have hwp : σ.invAdj w p = false := by
          simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hpw hσpw ⊢; omega
        have hm1 : σ.invAdj w u = σ.invAdj w p := hM.1 u p w hu hp hnw
        rw [invAdj_symm, hm1, hwp]
      have hstay : ∀ z : Fin n, G.Reach a z → M z := by
        intro z hr
        induction hr with
        | refl => exact ha
        | @step u v _ hadj ih =>
          apply Classical.byContradiction
          intro hnv
          have h0 := hno_cross u v ih hnv
          change σ.invAdj u v = true at hadj
          rw [h0] at hadj; cases hadj
      exact hny (hstay y (hconn a y))
    exact hny ⟨M', ⟨hM'_mod, ⟨x, Or.inl hxM⟩, hM'_prop⟩, Or.inl hxM, hM'y⟩
  · -- Subcase 2: `y` is adjacent to all of `M`
    have hya_t : σ.invAdj y a = true := hya
    have hyb_t : σ.invAdj y b = true := (hy_unif b hb).trans hya
    have hσya : σ y < σ a := by
      simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hya_t hay ⊢; omega
    have hσby : σ b < σ y := by
      simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hyb_t hyb ⊢; omega
    let M'' : Fin n → Prop := fun z =>
      M z ∨ ∃ u v : Fin n, M u ∧ M v ∧ u < z ∧ z < v ∧ σ v < σ z ∧ σ z < σ u
    have hM''y : M'' y := Or.inr ⟨a, b, ha, hb, hay, hyb, hσby, hσya⟩
    have hM''_mod : Graph.IsModule G M'' := by
      have hstep : ∀ w z : Fin n, ¬ M'' w → M'' z → σ.invAdj w z = σ.invAdj w a := by
        intro w z hnw hz
        have hnwM : ¬ M w := fun h => hnw (Or.inl h)
        rcases hz with hzM | ⟨u, v, huM, hvM, huz, hzv, hσvz, hσzu⟩
        · exact hM.1 z a w hzM ha hnwM
        · have hwu : σ.invAdj w u = σ.invAdj w a := hM.1 u a w huM ha hnwM
          have hwv : σ.invAdj w v = σ.invAdj w a := hM.1 v a w hvM ha hnwM
          have hne_wu : w ≠ u := fun h => hnwM (h ▸ huM)
          have hne_wv : w ≠ v := fun h => hnwM (h ▸ hvM)
          have hne_wz : w ≠ z := fun h => hnw (h ▸ Or.inr ⟨u, v, huM, hvM, huz, hzv, hσvz, hσzu⟩)
          have hne_wp : w.val ≠ u.val := fun h => hne_wu (Fin.ext h)
          have hne_vq : w.val ≠ v.val := fun h => hne_wv (Fin.ext h)
          have hne_zp : w.val ≠ z.val := fun h => hne_wz (Fin.ext h)
          have hne_wuv : (σ w).val ≠ (σ u).val := fun h => hne_wu (σ.injective (Fin.ext h))
          have hne_wvv : (σ w).val ≠ (σ v).val := fun h => hne_wv (σ.injective (Fin.ext h))
          have hne_wzv : (σ w).val ≠ (σ z).val := fun h => hne_wz (σ.injective (Fin.ext h))
          cases hwa : σ.invAdj w a
          · rw [hwa] at hwu hwv
            simp only [invAdj, decide_eq_false_iff_not, Fin.lt_def] at hwu hwv huz hzv hσvz hσzu ⊢
            omega
          · rw [hwa] at hwu hwv
            simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hwu hwv huz hzv hσvz hσzu ⊢
            by_cases hw_lt_u : w.val < u.val
            · omega
            · by_cases hv_lt_w : v.val < w.val
              · omega
              · exfalso; apply hnw; right
                exact ⟨u, v, huM, hvM, by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
                  by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega⟩
      intro u v w hu hv hnw
      exact (hstep w u hnw hu).trans (hstep w v hnw hv).symm
    have hM''_prop : ∃ w : Fin n, ¬ M'' w := by
      apply Classical.byContradiction
      intro hall
      have hcov : ∀ w : Fin n, M'' w := fun w => Classical.byContradiction (fun h => hall ⟨w, h⟩)
      have hall_cross : ∀ u w : Fin n, M u → ¬ M w → G.compl.adj u w = false := by
        intro u w hu hnw
        rcases (hcov w).resolve_left hnw with ⟨p, q, hp, hq, hpw, hwq, hσqw, hσwp⟩
        have hwp : σ.invAdj w p = true := by
          simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hpw hσwp ⊢; omega
        have hm1 : σ.invAdj w u = σ.invAdj w p := hM.1 u p w hu hp hnw
        have huw : σ.invAdj u w = true := by rw [invAdj_symm, hm1, hwp]
        have hne : u ≠ w := fun h => hnw (h ▸ hu)
        simp only [Graph.compl, hne, ↓reduceIte]
        change (!(σ.invAdj u w)) = false
        rw [huw]; rfl
      have hstay : ∀ z : Fin n, G.compl.Reach a z → M z := by
        intro z hr
        induction hr with
        | refl => exact ha
        | @step u v _ hadj ih =>
          apply Classical.byContradiction
          intro hnv
          have h0 := hall_cross u v ih hnv
          rw [h0] at hadj; cases hadj
      exact hny (hstay y (hcconn a y))
    exact hny ⟨M'', ⟨hM''_mod, ⟨x, Or.inl hxM⟩, hM''_prop⟩, Or.inl hxM, hM''y⟩

theorem symm_iso_adj {n : Nat} (σ : Perm n) (i j : Fin n) :
    (Graph.invGraph σ).adj i j = (Graph.invGraph σ.symm).adj (σ i) (σ j) := by
  change σ.invAdj i j = σ.symm.invAdj (σ i) (σ j)
  simp only [invAdj, symm_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩,
         fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩

theorem revComp_iso_adj {n : Nat} (σ : Perm n) (i j : Fin n) :
    (Graph.invGraph σ).adj i j = (Graph.invGraph σ.revComp).adj (rev n i) (rev n j) := by
  change σ.invAdj i j = σ.revComp.invAdj (rev n i) (rev n j)
  simp only [invAdj, revComp_apply, rev_rev, rev_lt_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Or.symm h, fun h => Or.symm h⟩

theorem conn_of_iso {n : Nat} {P Q : Perm n} (hiso : GraphIso P Q)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) :
    Graph.IsConnected (Graph.invGraph Q) ∧ Graph.IsConnected (Graph.invGraph Q).compl := by
  rcases hiso with ⟨ψ, hψ⟩
  have hψc : ∀ u v, (Graph.invGraph P).compl.adj u v = (Graph.invGraph Q).compl.adj (ψ u) (ψ v) := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [(Graph.invGraph P).compl.irrefl, (Graph.invGraph Q).compl.irrefl]
    · have hne : ψ u ≠ ψ v := fun h => huv (ψ.injective h)
      simp only [Graph.compl, huv, hne, ↓reduceIte]
      change (!(P.invAdj u v)) = (!(Q.invAdj (ψ u) (ψ v)))
      rw [hψ]
  constructor
  · intro u v
    have hf : ∀ a b, (Graph.invGraph P).Reach a b → (Graph.invGraph Q).Reach (ψ a) (ψ b) := by
      intro a b hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih' => exact Graph.Reach.step ih' (by change Q.invAdj _ _ = true; rw [← hψ]; exact hadj)
    simpa [apply_symm] using hf (ψ.symm u) (ψ.symm v) (hc1 (ψ.symm u) (ψ.symm v))
  · intro u v
    have hf : ∀ a b, (Graph.invGraph P).compl.Reach a b → (Graph.invGraph Q).compl.Reach (ψ a) (ψ b) := by
      intro a b hr; induction hr with
      | refl => exact Graph.Reach.refl _
      | step _ hadj ih' => exact Graph.Reach.step ih' (by rw [← hψc]; exact hadj)
    simpa [apply_symm] using hf (ψ.symm u) (ψ.symm v) (hc2 (ψ.symm u) (ψ.symm v))

theorem maxMod_isBlock {n : Nat} (σ : Perm n) (hn : 2 ≤ n)
    (hconn : Graph.IsConnected (Graph.invGraph σ))
    (hcconn : Graph.IsConnected (Graph.invGraph σ).compl) (x : Fin n) :
    ∃ (p v m : Nat), 0 < m ∧ m < n ∧ p + m ≤ n ∧ v + m ≤ n ∧
      (∀ z : Fin n, Graph.maxMod (Graph.invGraph σ) x z ↔ p ≤ z.val ∧ z.val < p + m) ∧
      IsBlock σ p v m := by
  classical
  have hpos_int : ∀ (P : Perm n) (hc1 : Graph.IsConnected (Graph.invGraph P))
      (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (u : Fin n),
      ∃ (p m : Nat), 0 < m ∧ m < n ∧ p + m ≤ n ∧
        ∀ z : Fin n, Graph.maxMod (Graph.invGraph P) u z ↔ p ≤ z.val ∧ z.val < p + m := by
    intro P hc1 hc2 u
    let C : Fin n → Bool := fun z => decide (Graph.maxMod (Graph.invGraph P) u z)
    have hCu : C u = true := by simp [C, Graph.maxMod_refl hn u]
    have hCpos : 0 < finCount C := by have := rankIn_lt_finCount C hCu; omega
    let a := nthOf C 0 hCpos
    let b := nthOf C (finCount C - 1) (by omega)
    have ha : Graph.maxMod (Graph.invGraph P) u a := by simpa [C] using nthOf_mem C 0 hCpos
    have hb : Graph.maxMod (Graph.invGraph P) u b := by simpa [C] using nthOf_mem C (finCount C - 1) (by omega)
    have ha_min : ∀ z : Fin n, Graph.maxMod (Graph.invGraph P) u z → a ≤ z := by
      intro z hz
      have hCz : C z = true := by simp [C, hz]
      apply Classical.byContradiction; intro hlt
      have hza : z < a := by simp only [Fin.lt_def, Fin.le_def] at hlt ⊢; omega
      have hr := rankIn_strict_mono C hCz hza
      rw [rankIn_nthOf C 0 hCpos] at hr; omega
    have hb_max : ∀ z : Fin n, Graph.maxMod (Graph.invGraph P) u z → z ≤ b := by
      intro z hz
      have hCz : C z = true := by simp [C, hz]
      apply Classical.byContradiction; intro hgt
      have hbz : b < z := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
      have hr1 := rankIn_strict_mono C (nthOf_mem C (finCount C - 1) (by omega)) hbz
      rw [rankIn_nthOf C (finCount C - 1) (by omega)] at hr1
      have hr2 := rankIn_lt_finCount C hCz; omega
    have hab_le : a.val ≤ b.val := by have := hb_max a ha; simp only [Fin.le_def] at this; omega
    have hiff : ∀ z : Fin n, Graph.maxMod (Graph.invGraph P) u z ↔ a.val ≤ z.val ∧ z.val < b.val + 1 := by
      intro z
      constructor
      · intro hz; have h1 := ha_min z hz; have h2 := hb_max z hz; simp only [Fin.le_def] at h1 h2; omega
      · rintro ⟨h1, h2⟩
        by_cases hza : z = a
        · subst hza; exact ha
        · by_cases hzb : z = b
          · subst hzb; exact hb
          · have h1' : a < z := by
              have : z.val ≠ a.val := fun h => hza (Fin.ext h)
              simp only [Fin.lt_def]; omega
            have h2' : z < b := by
              have : z.val ≠ b.val := fun h => hzb (Fin.ext h)
              simp only [Fin.lt_def]; omega
            exact maxMod_pos_contig P hn hc1 hc2 ha hb h1' h2'
    have hprop := (Graph.maxMod_isProperModule hn hc1 hc2 u).2.2
    rcases hprop with ⟨w, hnw⟩
    have hm_lt : b.val + 1 - a.val < n := by
      have hw : ¬ (a.val ≤ w.val ∧ w.val < b.val + 1) := fun h => hnw ((hiff w).mpr h)
      have := w.isLt; have := b.isLt; omega
    exact ⟨a.val, b.val + 1 - a.val, by omega, hm_lt, by have := b.isLt; omega, fun z => by rw [hiff z]; omega⟩
  have ⟨hconn_s, hcconn_s⟩ := conn_of_iso (graphIso_symm_perm σ) hconn hcconn
  rcases hpos_int σ hconn hcconn x with ⟨p, m, hm_pos, hm_lt, hpm_le, hp_iff⟩
  rcases hpos_int σ.symm hconn_s hcconn_s (σ x) with ⟨v, m', hm'_pos, _, hvm'_le, hv_iff⟩
  have hiff_both : ∀ z : Fin n, (p ≤ z.val ∧ z.val < p + m) ↔ (v ≤ (σ z).val ∧ (σ z).val < v + m') := fun z => by
    rw [← hp_iff z, maxMod_iff_of_iso (symm_iso_adj σ) x z, hv_iff (σ z)]
  have hcnt_int : ∀ (a len : Nat), a + len ≤ n →
      finCount (fun z : Fin n => decide (a ≤ z.val ∧ z.val < a + len)) = len := by
    intro a len hle
    have hsp : ∀ z : Fin n, decide (z.val < a + len) = (decide (z.val < a) || decide (a ≤ z.val ∧ z.val < a + len)) := by
      intro z; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have htot := finCount_lt (m := n) (a + len) hle
    rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
    · rw [finCount_lt (m := n) a (by omega)] at htot; omega
    · intro z ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
  have hm_eq : m = m' := by
    have h1 := finCount_eq_of_bij
      (fun z : Fin n => decide (p ≤ z.val ∧ z.val < p + m))
      (fun w : Fin n => decide (v ≤ w.val ∧ w.val < v + m')) σ σ.symm
      (fun z hz => ⟨by simp only [decide_eq_true_eq] at hz ⊢; exact (hiff_both z).mp hz, symm_apply σ z⟩)
      (fun w hw => ⟨by simp only [decide_eq_true_eq] at hw ⊢; exact (hiff_both (σ.symm w)).mpr (by simpa [apply_symm] using hw), apply_symm σ w⟩)
    rw [hcnt_int p m hpm_le, hcnt_int v m' hvm'_le] at h1
    exact h1
  subst hm_eq
  exact ⟨p, v, m, hm_pos, hm_lt, hpm_le, hvm'_le, hp_iff, hpm_le, hvm'_le, hiff_both⟩

/-! ### Part 2: Quotient Permutation, Symmetry Reduction, Miracle Lemma, and Case 3 -/

/-- Boolean predicate for starting positions of maximal proper modules of `invGraph P`. -/
noncomputable def isModStart {n : Nat} (P : Perm n) (x : Fin n) : Bool :=
  @decide (∀ y : Fin n, Graph.maxMod (Graph.invGraph P) x y → x ≤ y) (Classical.propDecidable _)

theorem nthOf_lt_nthOf {m : Nat} (P : Fin m → Bool) {i j : Nat}
    (hi : i < finCount P) (hj : j < finCount P) (hij : i < j) :
    nthOf P i hi < nthOf P j hj :=
  filter_finRange_sorted P i j
    (by rw [← List.countP_eq_length_filter]; exact hi)
    (by rw [← List.countP_eq_length_filter]; exact hj) hij

theorem isModStart_iff {n : Nat} (P : Perm n) (x : Fin n) :
    isModStart P x = true ↔ ∀ y : Fin n, Graph.maxMod (Graph.invGraph P) x y → x ≤ y := by
  simp only [isModStart, decide_eq_true_eq]

/-- Extract the canonical starting position of `x`'s maximal proper module in `P`. -/
noncomputable def modMin {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) : Fin n :=
  ⟨Classical.choose (maxMod_isBlock P hn hc1 hc2 x), by
    have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (maxMod_isBlock P hn hc1 hc2 x)))
    omega⟩

/-- Extract the canonical size of `x`'s maximal proper module in `P`. -/
noncomputable def modLen {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) : Nat :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (maxMod_isBlock P hn hc1 hc2 x)))

/-- Extract the canonical value-start of `x`'s maximal proper module in `P`. -/
noncomputable def modValMin {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) : Nat :=
  Classical.choose (Classical.choose_spec (maxMod_isBlock P hn hc1 hc2 x))

theorem mod_spec {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) :
    let p := (modMin P hn hc1 hc2 x).val
    let v := modValMin P hn hc1 hc2 x
    let m := modLen P hn hc1 hc2 x
    0 < m ∧ m < n ∧ p + m ≤ n ∧ v + m ≤ n ∧
    (∀ z : Fin n, Graph.maxMod (Graph.invGraph P) x z ↔ p ≤ z.val ∧ z.val < p + m) ∧
    IsBlock P p v m :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (maxMod_isBlock P hn hc1 hc2 x)))

theorem modMin_maxMod {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) :
    Graph.maxMod (Graph.invGraph P) x (modMin P hn hc1 hc2 x) := by
  have hs := mod_spec P hn hc1 hc2 x
  exact (hs.2.2.2.2.1 (modMin P hn hc1 hc2 x)).mpr (by omega)

theorem modMin_isModStart {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (x : Fin n) :
    isModStart P (modMin P hn hc1 hc2 x) = true := by
  rw [isModStart_iff]
  intro y hy
  have h1 := modMin_maxMod P hn hc1 hc2 x
  have h2 := Graph.maxMod_trans hc1 hc2 h1 hy
  have hs := (mod_spec P hn hc1 hc2 x).2.2.2.2.1 y
  have h3 := hs.mp h2
  simp only [Fin.le_def]; omega

theorem isModStart_eq_modMin {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) {x : Fin n}
    (hx : isModStart P x = true) :
    modMin P hn hc1 hc2 x = x := by
  apply Fin.ext
  have hmin := (isModStart_iff P x).mp hx (modMin P hn hc1 hc2 x) (modMin_maxMod P hn hc1 hc2 x)
  have hin := ((mod_spec P hn hc1 hc2 x).2.2.2.2.1 x).mp (Graph.maxMod_refl hn x)
  simp only [Fin.le_def] at hmin; omega

theorem mod_eq_of_maxMod {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) {x y : Fin n}
    (hxy : Graph.maxMod (Graph.invGraph P) x y) :
    modMin P hn hc1 hc2 x = modMin P hn hc1 hc2 y ∧
    modValMin P hn hc1 hc2 x = modValMin P hn hc1 hc2 y ∧
    modLen P hn hc1 hc2 x = modLen P hn hc1 hc2 y := by
  have hx := mod_spec P hn hc1 hc2 x
  have hy := mod_spec P hn hc1 hc2 y
  have hiff : ∀ z : Fin n,
      ((modMin P hn hc1 hc2 x).val ≤ z.val ∧ z.val < (modMin P hn hc1 hc2 x).val + modLen P hn hc1 hc2 x) ↔
      ((modMin P hn hc1 hc2 y).val ≤ z.val ∧ z.val < (modMin P hn hc1 hc2 y).val + modLen P hn hc1 hc2 y) := by
    intro z
    rw [← hx.2.2.2.2.1 z, ← hy.2.2.2.2.1 z]
    exact ⟨fun h => Graph.maxMod_trans hc1 hc2 (Graph.maxMod_symm hxy) h,
           fun h => Graph.maxMod_trans hc1 hc2 hxy h⟩
  have h1 := (hiff (modMin P hn hc1 hc2 x)).mp (by omega)
  have h2 := (hiff (modMin P hn hc1 hc2 y)).mpr (by omega)
  have h3 := (hiff ⟨(modMin P hn hc1 hc2 x).val + modLen P hn hc1 hc2 x - 1, by omega⟩).mp (by dsimp only; omega)
  have h4 := (hiff ⟨(modMin P hn hc1 hc2 y).val + modLen P hn hc1 hc2 y - 1, by omega⟩).mpr (by dsimp only; omega)
  dsimp only at h3 h4
  have hp : modMin P hn hc1 hc2 x = modMin P hn hc1 hc2 y := Fin.ext (by omega)
  have hm : modLen P hn hc1 hc2 x = modLen P hn hc1 hc2 y := by omega
  have hv_iff : ∀ z : Fin n,
      (modValMin P hn hc1 hc2 x ≤ (P z).val ∧ (P z).val < modValMin P hn hc1 hc2 x + modLen P hn hc1 hc2 x) ↔
      (modValMin P hn hc1 hc2 y ≤ (P z).val ∧ (P z).val < modValMin P hn hc1 hc2 y + modLen P hn hc1 hc2 y) := by
    intro z
    rw [← hx.2.2.2.2.2.2.2 z, ← hy.2.2.2.2.2.2.2 z, hp, hm]
  have hv1 := (hv_iff (P.symm ⟨modValMin P hn hc1 hc2 x, by omega⟩)).mp (by rw [apply_symm]; dsimp only; omega)
  have hv2 := (hv_iff (P.symm ⟨modValMin P hn hc1 hc2 y, by omega⟩)).mpr (by rw [apply_symm]; dsimp only; omega)
  rw [apply_symm] at hv1 hv2; dsimp only at hv1 hv2
  exact ⟨hp, by omega, hm⟩

/-- Any graph isomorphism `φ : invGraph P ≅ invGraph Q` induces a bijection between module starters,
    hence `finCount (isModStart P) = finCount (isModStart Q)` and a quotient graph isomorphism `φBar : Perm (finCount (isModStart P))`! -/
theorem numMods_eq_of_iso {n : Nat} {P Q : Perm n} (hn : 2 ≤ n)
    (hc1P : Graph.IsConnected (Graph.invGraph P)) (hc2P : Graph.IsConnected (Graph.invGraph P).compl)
    (hc1Q : Graph.IsConnected (Graph.invGraph Q)) (hc2Q : Graph.IsConnected (Graph.invGraph Q).compl)
    {φ : Perm n} (hφ : ∀ i j, P.invAdj i j = Q.invAdj (φ i) (φ j)) :
    finCount (isModStart P) = finCount (isModStart Q) := by
  have hφ' : ∀ i j, (Graph.invGraph P).adj i j = (Graph.invGraph Q).adj (φ i) (φ j) := hφ
  apply finCount_eq_of_bij (isModStart P) (isModStart Q)
    (fun x => modMin Q hn hc1Q hc2Q (φ x))
    (fun y => modMin P hn hc1P hc2P (φ.symm y))
  · intro x hx
    refine ⟨modMin_isModStart Q hn hc1Q hc2Q (φ x), ?_⟩
    have h1 : Graph.maxMod (Graph.invGraph Q) (φ x) (modMin Q hn hc1Q hc2Q (φ x)) :=
      modMin_maxMod Q hn hc1Q hc2Q (φ x)
    have h2 : Graph.maxMod (Graph.invGraph P) x (φ.symm (modMin Q hn hc1Q hc2Q (φ x))) :=
      (maxMod_iff_of_iso hφ' _ _).mpr (by rw [apply_symm]; exact h1)
    exact ((mod_eq_of_maxMod P hn hc1P hc2P h2).1.symm).trans (isModStart_eq_modMin P hn hc1P hc2P hx)
  · intro y hy
    refine ⟨modMin_isModStart P hn hc1P hc2P (φ.symm y), ?_⟩
    have h1 : Graph.maxMod (Graph.invGraph P) (φ.symm y) (modMin P hn hc1P hc2P (φ.symm y)) :=
      modMin_maxMod P hn hc1P hc2P (φ.symm y)
    have h2 : Graph.maxMod (Graph.invGraph Q) y (φ (modMin P hn hc1P hc2P (φ.symm y))) := by
      have := (maxMod_iff_of_iso hφ' _ _).mp h1
      rwa [apply_symm] at this
    exact ((mod_eq_of_maxMod Q hn hc1Q hc2Q h2).1.symm).trans (isModStart_eq_modMin Q hn hc1Q hc2Q hy)

/-- Build the prime quotient permutation `π : Perm (finCount (isModStart P))` for any connected & co-connected `P`. -/
theorem exists_prime_quotient {n : Nat} (P : Perm n) (hn : 2 ≤ n)
    (hc1 : Graph.IsConnected (Graph.invGraph P))
    (hc2 : Graph.IsConnected (Graph.invGraph P).compl) :
    have hcs := (conn_of_iso (graphIso_symm_perm P) hc1 hc2).1
    have hccs := (conn_of_iso (graphIso_symm_perm P) hc1 hc2).2
    have hkeq : finCount (isModStart P) = finCount (isModStart P.symm) :=
      numMods_eq_of_iso hn hc1 hc2 hcs hccs (symm_iso_adj P)
    ∃ π : Perm (finCount (isModStart P)),
      Graph.IsPrime (Graph.invGraph π) ∧
      (∀ i j : Fin (finCount (isModStart P)),
        π.invAdj i j = P.invAdj (nthOf (isModStart P) i.val i.isLt) (nthOf (isModStart P) j.val j.isLt)) ∧
      (∀ i : Fin (finCount (isModStart P)),
        Graph.maxMod (Graph.invGraph P.symm)
          (nthOf (isModStart P.symm) (π i).val (by rw [← hkeq]; exact (π i).isLt))
          (P (nthOf (isModStart P) i.val i.isLt))) := by
  intro hcs hccs hkeq
  let k := finCount (isModStart P)
  let sP : Fin k → Fin n := fun i => nthOf (isModStart P) i.val i.isLt
  let sS : Fin k → Fin n := fun j => nthOf (isModStart P.symm) j.val (by rw [← hkeq]; exact j.isLt)
  have hsP_st : ∀ i : Fin k, isModStart P (sP i) = true := fun i => nthOf_mem _ _ _
  have hsS_st : ∀ j : Fin k, isModStart P.symm (sS j) = true := fun j => nthOf_mem _ _ _
  -- `πFun i := rankIn (isModStart P.symm) (modMin P.symm (P (sP i)))`
  let πFun : Fin k → Fin k := fun i =>
    let y := modMin P.symm hn hcs hccs (P (sP i))
    ⟨rankIn (isModStart P.symm) y, by
      change rankIn (isModStart P.symm) y < finCount (isModStart P)
      rw [hkeq]; exact rankIn_lt_finCount (isModStart P.symm) (modMin_isModStart P.symm hn hcs hccs _)⟩
  let πInv : Fin k → Fin k := fun j =>
    let x := modMin P hn hc1 hc2 (P.symm (sS j))
    ⟨rankIn (isModStart P) x, rankIn_lt_finCount (isModStart P) (modMin_isModStart P hn hc1 hc2 _)⟩
  have hleft : ∀ i : Fin k, πInv (πFun i) = i := by
    intro i
    let y := modMin P.symm hn hcs hccs (P (sP i))
    have hy_st : isModStart P.symm y = true := modMin_isModStart P.symm hn hcs hccs _
    have hsS_eq : sS (πFun i) = y := nthOf_rankIn (isModStart P.symm) hy_st
    have hmy : Graph.maxMod (Graph.invGraph P.symm) (P (sP i)) y := modMin_maxMod P.symm hn hcs hccs _
    have hmx : Graph.maxMod (Graph.invGraph P) (sP i) (P.symm y) :=
      (maxMod_iff_of_iso (symm_iso_adj P) _ _).mpr (by rw [apply_symm]; exact hmy)
    have hm_eq : modMin P hn hc1 hc2 (P.symm y) = sP i :=
      ((mod_eq_of_maxMod P hn hc1 hc2 hmx).1.symm).trans (isModStart_eq_modMin P hn hc1 hc2 (hsP_st i))
    apply Fin.ext
    dsimp only [πInv]
    rw [hsS_eq, hm_eq]
    exact rankIn_nthOf (isModStart P) i.val i.isLt
  have hright : ∀ j : Fin k, πFun (πInv j) = j := by
    intro j
    let x := modMin P hn hc1 hc2 (P.symm (sS j))
    have hx_st : isModStart P x = true := modMin_isModStart P hn hc1 hc2 _
    have hsP_eq : sP (πInv j) = x := nthOf_rankIn (isModStart P) hx_st
    have hmx : Graph.maxMod (Graph.invGraph P) (P.symm (sS j)) x := modMin_maxMod P hn hc1 hc2 _
    have hmy : Graph.maxMod (Graph.invGraph P.symm) (sS j) (P x) := by
      have := (maxMod_iff_of_iso (symm_iso_adj P) _ _).mp hmx; rwa [apply_symm] at this
    have hm_eq : modMin P.symm hn hcs hccs (P x) = sS j :=
      ((mod_eq_of_maxMod P.symm hn hcs hccs hmy).1.symm).trans (isModStart_eq_modMin P.symm hn hcs hccs (hsS_st j))
    apply Fin.ext
    dsimp only [πFun]
    rw [hsP_eq, hm_eq]
    exact rankIn_nthOf (isModStart P.symm) j.val (by rw [← hkeq]; exact j.isLt)
  let π : Perm k := ⟨πFun, πInv, hleft, hright⟩
  have hπ_maxMod : ∀ i : Fin k, Graph.maxMod (Graph.invGraph P.symm) (sS (π i)) (P (sP i)) := fun i => by
    have hs : sS (π i) = modMin P.symm hn hcs hccs (P (sP i)) :=
      nthOf_rankIn (isModStart P.symm) (modMin_isModStart P.symm hn hcs hccs _)
    rw [hs]
    exact Graph.maxMod_symm (modMin_maxMod P.symm hn hcs hccs (P (sP i)))
  -- Order equivalence: `i < j ↔ sP i < sP j` and `π i < π j ↔ P (sP i) < P (sP j)`!
  have hsP_lt : ∀ i j : Fin k, i < j ↔ sP i < sP j := by
    intro i j
    constructor
    · intro hij
      exact nthOf_lt_nthOf (isModStart P) i.isLt j.isLt hij
    · intro hlt
      have hr := rankIn_strict_mono (isModStart P) (hsP_st i) hlt
      dsimp only [sP] at hr
      rw [rankIn_nthOf, rankIn_nthOf] at hr; exact hr
  have hπ_lt : ∀ i j : Fin k, π i < π j ↔ P (sP i) < P (sP j) := by
    intro i j
    have hys : ∀ a b : Fin k, π a < π b ↔ sS (π a) < sS (π b) := fun a b => by
      constructor
      · intro hab
        exact nthOf_lt_nthOf (isModStart P.symm) (by rw [← hkeq]; exact (π a).isLt) (by rw [← hkeq]; exact (π b).isLt) hab
      · intro hlt
        have hr := rankIn_strict_mono (isModStart P.symm) (hsS_st (π a)) hlt
        dsimp only [sS] at hr
        rw [rankIn_nthOf, rankIn_nthOf] at hr; exact hr
    rw [hys i j]
    by_cases hij : i = j
    · subst hij; simp only [Fin.lt_def]; omega
    · have hne_s : sS (π i) ≠ sS (π j) := fun h => hij (π.injective (by
        apply Fin.ext
        have := congrArg (rankIn (isModStart P.symm)) h
        dsimp only [sS] at this
        rw [rankIn_nthOf, rankIn_nthOf] at this; exact this))
      have hdisj : ¬ Graph.maxMod (Graph.invGraph P.symm) (sS (π i)) (sS (π j)) := fun hm => by
        have h1 := (mod_eq_of_maxMod P.symm hn hcs hccs hm).1
        rw [isModStart_eq_modMin P.symm hn hcs hccs (hsS_st (π i)),
            isModStart_eq_modMin P.symm hn hcs hccs (hsS_st (π j))] at h1
        exact hne_s h1
      have hi_s := mod_spec P.symm hn hcs hccs (sS (π i))
      have hj_s := mod_spec P.symm hn hcs hccs (sS (π j))
      have hi_min := isModStart_eq_modMin P.symm hn hcs hccs (hsS_st (π i))
      have hj_min := isModStart_eq_modMin P.symm hn hcs hccs (hsS_st (π j))
      have hPi_in : (sS (π i)).val ≤ (P (sP i)).val ∧ (P (sP i)).val < (sS (π i)).val + modLen P.symm hn hcs hccs (sS (π i)) := by
        have := (hi_s.2.2.2.2.1 (P (sP i))).mp (hπ_maxMod i); rwa [hi_min] at this
      have hPj_in : (sS (π j)).val ≤ (P (sP j)).val ∧ (P (sP j)).val < (sS (π j)).val + modLen P.symm hn hcs hccs (sS (π j)) := by
        have := (hj_s.2.2.2.2.1 (P (sP j))).mp (hπ_maxMod j); rwa [hj_min] at this
      have hsep1 : (sS (π i)).val < (sS (π j)).val → (sS (π i)).val + modLen P.symm hn hcs hccs (sS (π i)) ≤ (sS (π j)).val := by
        intro hlt
        apply Classical.byContradiction; intro hgt
        apply hdisj
        exact (hi_s.2.2.2.2.1 (sS (π j))).mpr (by rw [hi_min]; omega)
      have hsep2 : (sS (π j)).val < (sS (π i)).val → (sS (π j)).val + modLen P.symm hn hcs hccs (sS (π j)) ≤ (sS (π i)).val := by
        intro hlt
        apply Classical.byContradiction; intro hgt
        apply hdisj
        exact Graph.maxMod_symm ((hj_s.2.2.2.2.1 (sS (π i))).mpr (by rw [hj_min]; omega))
      have hne_v : (sS (π i)).val ≠ (sS (π j)).val := fun h => hne_s (Fin.ext h)
      simp only [Fin.lt_def]
      constructor
      · intro h; have := hsep1 h; omega
      · intro h; apply Classical.byContradiction; intro hge; have := hsep2 (by omega); omega
  have hπ_adj : ∀ i j : Fin k, π.invAdj i j = P.invAdj (sP i) (sP j) := by
    intro i j
    simp only [invAdj]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [hπ_lt j i, hπ_lt i j, hsP_lt i j, hsP_lt j i]
  -- Prove `Graph.IsPrime (Graph.invGraph π)`!
  have hπ_prime : Graph.IsPrime (Graph.invGraph π) := by
    rintro ⟨Q, hQmod, ⟨i1, i2, hi12, hQi1, hQi2⟩, ⟨j0, hnj0⟩⟩
    let M : Fin n → Prop := fun x => ∃ i : Fin k, Q i ∧ Graph.maxMod (Graph.invGraph P) (sP i) x
    have hM_mod : Graph.IsModule (Graph.invGraph P) M := by
      rintro u v w ⟨iu, hQiu, hu⟩ ⟨iv, hQiv, hv⟩ hnw
      let iw : Fin k := ⟨rankIn (isModStart P) (modMin P hn hc1 hc2 w),
        rankIn_lt_finCount (isModStart P) (modMin_isModStart P hn hc1 hc2 w)⟩
      have hsw : sP iw = modMin P hn hc1 hc2 w := nthOf_rankIn (isModStart P) (modMin_isModStart P hn hc1 hc2 w)
      have hmw : Graph.maxMod (Graph.invGraph P) (sP iw) w := by rw [hsw]; exact Graph.maxMod_symm (modMin_maxMod P hn hc1 hc2 w)
      have hQnw : ¬ Q iw := fun hq => hnw ⟨iw, hq, hmw⟩
      have hadj_blk : ∀ (a b : Fin k) (ua ub : Fin n), a ≠ b →
          Graph.maxMod (Graph.invGraph P) (sP a) ua →
          Graph.maxMod (Graph.invGraph P) (sP b) ub →
          P.invAdj ua ub = P.invAdj (sP a) (sP b) := by
        intro a b ua ub hab hua hub
        have hMa := Graph.maxMod_isProperModule hn hc1 hc2 (sP a)
        have hMb := Graph.maxMod_isProperModule hn hc1 hc2 (sP b)
        have hnot_ab : ¬ Graph.maxMod (Graph.invGraph P) (sP a) (sP b) := fun hm => by
          have h1 := (mod_eq_of_maxMod P hn hc1 hc2 hm).1
          rw [isModStart_eq_modMin P hn hc1 hc2 (hsP_st a),
              isModStart_eq_modMin P hn hc1 hc2 (hsP_st b)] at h1
          apply hab; apply Fin.ext
          have := congrArg (rankIn (isModStart P)) h1
          dsimp only [sP] at this
          rw [rankIn_nthOf, rankIn_nthOf] at this; exact this
        have hnot_b_ua : ¬ Graph.maxMod (Graph.invGraph P) (sP b) ua := fun hm =>
          hnot_ab (Graph.maxMod_trans hc1 hc2 hua (Graph.maxMod_symm hm))
        have hnot_a_ub : ¬ Graph.maxMod (Graph.invGraph P) (sP a) ub := fun hm =>
          hnot_ab (Graph.maxMod_trans hc1 hc2 hm (Graph.maxMod_symm hub))
        have h1 : P.invAdj ub ua = P.invAdj ub (sP a) := hMa.1 ua (sP a) ub hua (Graph.maxMod_refl hn _) hnot_a_ub
        have h2 : P.invAdj (sP a) ub = P.invAdj (sP a) (sP b) := hMb.1 ub (sP b) (sP a) hub (Graph.maxMod_refl hn _)
          (fun hm => hnot_ab (Graph.maxMod_symm hm))
        rw [invAdj_symm P ua ub, h1, invAdj_symm P ub (sP a), h2]
      have hiw_iu : iw ≠ iu := fun h => hQnw (h ▸ hQiu)
      have hiw_iv : iw ≠ iv := fun h => hQnw (h ▸ hQiv)
      change P.invAdj w u = P.invAdj w v
      rw [hadj_blk iw iu w u hiw_iu hmw hu, hadj_blk iw iv w v hiw_iv hmw hv,
          ← hπ_adj iw iu, ← hπ_adj iw iv]
      exact hQmod iu iv iw hQiu hQiv hQnw
    have hM_prop : Graph.IsProperModule (Graph.invGraph P) M := by
      refine ⟨hM_mod, ⟨sP i1, i1, hQi1, Graph.maxMod_refl hn _⟩, ⟨sP j0, ?_⟩⟩
      rintro ⟨i, hQi, hm⟩
      have h1 := (mod_eq_of_maxMod P hn hc1 hc2 hm).1
      rw [isModStart_eq_modMin P hn hc1 hc2 (hsP_st i),
          isModStart_eq_modMin P hn hc1 hc2 (hsP_st j0)] at h1
      have heq : i = j0 := Fin.ext (by
        have := congrArg (rankIn (isModStart P)) h1
        dsimp only [sP] at this
        rw [rankIn_nthOf, rankIn_nthOf] at this; exact this)
      exact hnj0 (heq ▸ hQi)
    have h12 : Graph.maxMod (Graph.invGraph P) (sP i1) (sP i2) :=
      ⟨M, hM_prop, ⟨i1, hQi1, Graph.maxMod_refl hn _⟩, ⟨i2, hQi2, Graph.maxMod_refl hn _⟩⟩
    have h1 := (mod_eq_of_maxMod P hn hc1 hc2 h12).1
    rw [isModStart_eq_modMin P hn hc1 hc2 (hsP_st i1),
        isModStart_eq_modMin P hn hc1 hc2 (hsP_st i2)] at h1
    apply hi12; apply Fin.ext
    have := congrArg (rankIn (isModStart P)) h1
    dsimp only [sP] at this
    rw [rankIn_nthOf, rankIn_nthOf] at this; exact this
  exact ⟨π, hπ_prime, hπ_adj, hπ_maxMod⟩

/-- **Case 3 Main Theorem**: If `invGraph σ` and `(invGraph σ).compl` are both connected (`2 ≤ n`),
    then `InClass σ`, `InClass τ`, `GraphIso σ τ`, and the strong IH imply `Conjugate σ τ`! -/
theorem case3_primeQuotient {n : Nat} {σ τ : Perm n} (hn : 2 ≤ n)
    (hσ : InClass σ) (hτ : InClass τ) (hiso : GraphIso σ τ)
    (hconn : Graph.IsConnected (Graph.invGraph σ))
    (hcconn : Graph.IsConnected (Graph.invGraph σ).compl)
    (ih : ∀ m, m < n → ∀ A B : Perm m, InClass A → InClass B → GraphIso A B → Conjugate A B) :
    Conjugate σ τ := by
  classical
  have ⟨hconnτ, hcconnτ⟩ := conn_of_iso hiso hconn hcconn
  rcases exists_prime_quotient σ hn hconn hcconn with ⟨πσ, hπσ_prime, hπσ_adj, hπσ_mm⟩
  rcases exists_prime_quotient τ hn hconnτ hcconnτ with ⟨πτ, _hπτ_prime, hπτ_adj, hπτ_mm⟩
  rcases hiso with ⟨φ, hφ⟩
  have hφ_adj : ∀ i j : Fin n, (Graph.invGraph σ).adj i j = (Graph.invGraph τ).adj (φ i) (φ j) := hφ
  let k := finCount (isModStart σ)
  have hk_eq : k = finCount (isModStart τ) := numMods_eq_of_iso hn hconn hcconn hconnτ hcconnτ hφ
  let sσ : Fin k → Fin n := fun i => nthOf (isModStart σ) i.val i.isLt
  let sτ : Fin k → Fin n := fun j => nthOf (isModStart τ) j.val (by rw [← hk_eq]; exact j.isLt)
  have hsσ_st : ∀ i : Fin k, isModStart σ (sσ i) = true := fun i => nthOf_mem _ _ _
  have hsτ_st : ∀ j : Fin k, isModStart τ (sτ j) = true := fun j => nthOf_mem _ _ _
  -- Step 1: Build the induced quotient isomorphism `φBar : Perm k` from `πσ` to `πτ` (cast along `hk_eq`)!
  let φBarFun : Fin k → Fin k := fun i =>
    ⟨rankIn (isModStart τ) (modMin τ hn hconnτ hcconnτ (φ (sσ i))), by
      change rankIn (isModStart τ) _ < k
      rw [hk_eq]; exact rankIn_lt_finCount (isModStart τ) (modMin_isModStart τ hn hconnτ hcconnτ _)⟩
  let φBarInv : Fin k → Fin k := fun j =>
    ⟨rankIn (isModStart σ) (modMin σ hn hconn hcconn (φ.symm (sτ j))),
      rankIn_lt_finCount (isModStart σ) (modMin_isModStart σ hn hconn hcconn _)⟩
  have hφBar_left : ∀ i : Fin k, φBarInv (φBarFun i) = i := by
    intro i
    let y := modMin τ hn hconnτ hcconnτ (φ (sσ i))
    have hsτ_eq : sτ (φBarFun i) = y := nthOf_rankIn (isModStart τ) (modMin_isModStart τ hn hconnτ hcconnτ _)
    have hmy : Graph.maxMod (Graph.invGraph τ) (φ (sσ i)) y := modMin_maxMod τ hn hconnτ hcconnτ _
    have hmx : Graph.maxMod (Graph.invGraph σ) (sσ i) (φ.symm y) :=
      (maxMod_iff_of_iso hφ_adj _ _).mpr (by rw [apply_symm]; exact hmy)
    have hmeq : modMin σ hn hconn hcconn (φ.symm y) = sσ i :=
      ((mod_eq_of_maxMod σ hn hconn hcconn hmx).1.symm).trans (isModStart_eq_modMin σ hn hconn hcconn (hsσ_st i))
    apply Fin.ext; dsimp only [φBarInv]; rw [hsτ_eq, hmeq]
    exact rankIn_nthOf (isModStart σ) i.val i.isLt
  have hφBar_right : ∀ j : Fin k, φBarFun (φBarInv j) = j := by
    intro j
    let x := modMin σ hn hconn hcconn (φ.symm (sτ j))
    have hsσ_eq : sσ (φBarInv j) = x := nthOf_rankIn (isModStart σ) (modMin_isModStart σ hn hconn hcconn _)
    have hmx : Graph.maxMod (Graph.invGraph σ) (φ.symm (sτ j)) x := modMin_maxMod σ hn hconn hcconn _
    have hmy : Graph.maxMod (Graph.invGraph τ) (sτ j) (φ x) := by
      have := (maxMod_iff_of_iso hφ_adj _ _).mp hmx; rwa [apply_symm] at this
    have hmeq : modMin τ hn hconnτ hcconnτ (φ x) = sτ j :=
      ((mod_eq_of_maxMod τ hn hconnτ hcconnτ hmy).1.symm).trans (isModStart_eq_modMin τ hn hconnτ hcconnτ (hsτ_st j))
    apply Fin.ext; dsimp only [φBarFun]; rw [hsσ_eq, hmeq]
    exact rankIn_nthOf (isModStart τ) j.val (by rw [← hk_eq]; exact j.isLt)
  let φBar : Perm k := ⟨φBarFun, φBarInv, hφBar_left, hφBar_right⟩
  have hφBar_mm : ∀ i : Fin k, Graph.maxMod (Graph.invGraph τ) (sτ (φBar i)) (φ (sσ i)) := fun i => by
    have hs : sτ (φBar i) = modMin τ hn hconnτ hcconnτ (φ (sσ i)) :=
      nthOf_rankIn (isModStart τ) (modMin_isModStart τ hn hconnτ hcconnτ _)
    rw [hs]; exact Graph.maxMod_symm (modMin_maxMod τ hn hconnτ hcconnτ _)
  -- Cast `πτ` from `Perm (finCount (isModStart τ))` to `Perm k`!
  let πτ' : Perm k := hk_eq ▸ πτ
  have hπτ'_adj : ∀ a b : Fin k, πτ'.invAdj a b = τ.invAdj (sτ a) (sτ b) := by
    have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (P : Perm m2) (a b : Fin m1),
        (h ▸ P : Perm m1).invAdj a b = P.invAdj ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩ := by
      intro m1 m2 h P a b; subst h; rfl
    intro a b
    exact (hcast k (finCount (isModStart τ)) hk_eq πτ a b).trans (hπτ_adj _ _)
  have hφBar_iso : ∀ i j : Fin k, πσ.invAdj i j = πτ'.invAdj (φBar i) (φBar j) := by
    intro i j
    rw [hπσ_adj i j, hπτ'_adj (φBar i) (φBar j), hφ (sσ i) (sσ j)]
    by_cases hij : i = j
    · subst hij
      have h1 : τ.invAdj (φ (sσ i)) (φ (sσ i)) = false := (Graph.invGraph τ).irrefl _
      have h2 : τ.invAdj (sτ (φBar i)) (sτ (φBar i)) = false := (Graph.invGraph τ).irrefl _
      rw [h1, h2]
    · have hne : φBar i ≠ φBar j := fun h => hij (φBar.injective h)
      have hMi := Graph.maxMod_isProperModule hn hconnτ hcconnτ (sτ (φBar i))
      have hMj := Graph.maxMod_isProperModule hn hconnτ hcconnτ (sτ (φBar j))
      have hdisj : ¬ Graph.maxMod (Graph.invGraph τ) (sτ (φBar i)) (sτ (φBar j)) := fun hm => by
        have h1 := (mod_eq_of_maxMod τ hn hconnτ hcconnτ hm).1
        rw [isModStart_eq_modMin τ hn hconnτ hcconnτ (hsτ_st (φBar i)),
            isModStart_eq_modMin τ hn hconnτ hcconnτ (hsτ_st (φBar j))] at h1
        apply hne; apply Fin.ext
        have := congrArg (rankIn (isModStart τ)) h1
        dsimp only [sτ] at this
        rw [rankIn_nthOf, rankIn_nthOf] at this; exact this
      have hni : ¬ Graph.maxMod (Graph.invGraph τ) (sτ (φBar i)) (φ (sσ j)) := fun hm =>
        hdisj (Graph.maxMod_trans hconnτ hcconnτ hm (Graph.maxMod_symm (hφBar_mm j)))
      have hnj : ¬ Graph.maxMod (Graph.invGraph τ) (sτ (φBar j)) (sτ (φBar i)) := fun hm =>
        hdisj (Graph.maxMod_symm hm)
      have h1 : τ.invAdj (φ (sσ j)) (φ (sσ i)) = τ.invAdj (φ (sσ j)) (sτ (φBar i)) :=
        hMi.1 (φ (sσ i)) (sτ (φBar i)) (φ (sσ j)) (hφBar_mm i) (Graph.maxMod_refl hn _) hni
      have h2 : τ.invAdj (sτ (φBar i)) (φ (sσ j)) = τ.invAdj (sτ (φBar i)) (sτ (φBar j)) :=
        hMj.1 (φ (sσ j)) (sτ (φBar j)) (sτ (φBar i)) (hφBar_mm j) (Graph.maxMod_refl hn _) hnj
      rw [invAdj_symm τ (φ (sσ i)) (φ (sσ j)), h1, invAdj_symm τ (φ (sσ j)) (sτ (φBar i)), h2]
  -- Step 2: Apply Gallai's `prime_perm_four_symmetries` to align `τ` → `τ'` with `φBar' = id`!
  -- Helper A (`revComp` alignment): if `P` is connected & co-connected with `finCount (isModStart P) = k`,
  -- then `rev n` reverses the `k` maximal modules: block `j` of `P` maps to block `rev k j` of `P.revComp`!
  have hrev_blocks : ∀ (P : Perm n) (hc1 : Graph.IsConnected (Graph.invGraph P))
      (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (hkP : k = finCount (isModStart P)),
      let hc1' := (conn_of_iso (graphIso_revComp P) hc1 hc2).1
      let hc2' := (conn_of_iso (graphIso_revComp P) hc1 hc2).2
      have hkP' : k = finCount (isModStart P.revComp) := hkP.trans (numMods_eq_of_iso hn hc1 hc2 hc1' hc2' (revComp_iso_adj P))
      ∀ (j : Fin k) (z : Fin n),
        Graph.maxMod (Graph.invGraph P) (nthOf (isModStart P) j.val (by rw [← hkP]; exact j.isLt)) z →
        Graph.maxMod (Graph.invGraph P.revComp)
          (nthOf (isModStart P.revComp) (rev k j).val (by rw [← hkP']; exact (rev k j).isLt))
          (rev n z) := by
    intro P hc1 hc2 hkP hc1' hc2' hkP' j z hmz
    -- Let `rOf i := modMin P.revComp (rev n (nthOf (isModStart P) i))`.
    -- Show `rOf` is strictly DECREASING in `i` (`i1 < i2 → rOf i2 < rOf i1`)!
    let s1 : Fin k → Fin n := fun i => nthOf (isModStart P) i.val (by rw [← hkP]; exact i.isLt)
    let rOf : Fin k → Fin n := fun i => modMin P.revComp hn hc1' hc2' (rev n (s1 i))
    have hrOf_st : ∀ i : Fin k, isModStart P.revComp (rOf i) = true := fun i =>
      modMin_isModStart P.revComp hn hc1' hc2' _
    have hrOf_dec : ∀ a b : Fin k, a < b → rOf b < rOf a := by
      intro a b hab
      have hlt_s : s1 a < s1 b :=
        nthOf_lt_nthOf (isModStart P) (by rw [← hkP]; exact a.isLt) (by rw [← hkP]; exact b.isLt) hab
      -- Block `a` lies strictly to the left of block `b`: `∀ u ∈ block a, ∀ v ∈ block b, u < v`!
      have ha_s := mod_spec P hn hc1 hc2 (s1 a)
      have hb_s := mod_spec P hn hc1 hc2 (s1 b)
      have ha_m : modMin P hn hc1 hc2 (s1 a) = s1 a :=
        isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem (isModStart P) a.val (by rw [← hkP]; exact a.isLt))
      have hb_m : modMin P hn hc1 hc2 (s1 b) = s1 b :=
        isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem (isModStart P) b.val (by rw [← hkP]; exact b.isLt))
      have hdisj : (s1 a).val + modLen P hn hc1 hc2 (s1 a) ≤ (s1 b).val := by
        apply Classical.byContradiction; intro hgt
        have hmb : Graph.maxMod (Graph.invGraph P) (s1 a) (s1 b) :=
          (ha_s.2.2.2.2.1 (s1 b)).mpr (by rw [ha_m]; simp only [Fin.lt_def] at hlt_s; omega)
        have h1 := (mod_eq_of_maxMod P hn hc1 hc2 hmb).1
        rw [ha_m, hb_m] at h1; rw [h1] at hlt_s; simp only [Fin.lt_def] at hlt_s; omega
      -- Since `rOf a` lies in `rev n (block a)` and `rOf b` lies in `rev n (block b)`, `rOf b < rOf a`!
      have hra_mm : Graph.maxMod (Graph.invGraph P.revComp) (rev n (s1 a)) (rOf a) := modMin_maxMod P.revComp hn hc1' hc2' _
      have hrb_mm : Graph.maxMod (Graph.invGraph P.revComp) (rev n (s1 b)) (rOf b) := modMin_maxMod P.revComp hn hc1' hc2' _
      have hra_in : Graph.maxMod (Graph.invGraph P) (s1 a) (rev n (rOf a)) :=
        (maxMod_iff_of_iso (revComp_iso_adj P) _ _).mpr (by rw [rev_rev]; exact hra_mm)
      have hrb_in : Graph.maxMod (Graph.invGraph P) (s1 b) (rev n (rOf b)) :=
        (maxMod_iff_of_iso (revComp_iso_adj P) _ _).mpr (by rw [rev_rev]; exact hrb_mm)
      have h1 := (ha_s.2.2.2.2.1 (rev n (rOf a))).mp hra_in; rw [ha_m] at h1
      have h2 := (hb_s.2.2.2.2.1 (rev n (rOf b))).mp hrb_in; rw [hb_m] at h2
      have hrev_lt : rev n (rOf a) < rev n (rOf b) := by simp only [Fin.lt_def]; omega
      exact (rev_lt_iff (rOf a) (rOf b)).mp hrev_lt
    -- Therefore `i ↦ rankIn (isModStart P.revComp) (rOf i)` is a strictly decreasing `Perm k`, hence `= rev k`!
    let fRank : Fin k → Fin k := fun i =>
      ⟨rankIn (isModStart P.revComp) (rOf i), by rw [hkP']; exact rankIn_lt_finCount _ (hrOf_st i)⟩
    have hfRank_dec : ∀ a b : Fin k, a < b → fRank b < fRank a := fun a b hab =>
      rankIn_strict_mono (isModStart P.revComp) (hrOf_st b) (hrOf_dec a b hab)
    -- Build inverse of `fRank` to apply `perm_eq_rev_of_anti`!
    let s2 : Fin k → Fin n := fun i => nthOf (isModStart P.revComp) i.val (by rw [← hkP']; exact i.isLt)
    let gRank : Fin k → Fin k := fun i =>
      ⟨rankIn (isModStart P) (modMin P hn hc1 hc2 (rev n (s2 i))), by
        rw [hkP]; exact rankIn_lt_finCount _ (modMin_isModStart P hn hc1 hc2 _)⟩
    have hfg : ∀ a : Fin k, gRank (fRank a) = a := by
      intro a
      have hs2_eq : s2 (fRank a) = rOf a := nthOf_rankIn (isModStart P.revComp) (hrOf_st a)
      have h1 : Graph.maxMod (Graph.invGraph P) (s1 a) (rev n (rOf a)) :=
        (maxMod_iff_of_iso (revComp_iso_adj P) _ _).mpr (by rw [rev_rev]; exact modMin_maxMod P.revComp hn hc1' hc2' _)
      have h2 : modMin P hn hc1 hc2 (rev n (rOf a)) = s1 a :=
        ((mod_eq_of_maxMod P hn hc1 hc2 h1).1.symm).trans (isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem _ _ _))
      apply Fin.ext; dsimp only [gRank]; rw [hs2_eq, h2]; exact rankIn_nthOf _ _ _
    have hgf : ∀ b : Fin k, fRank (gRank b) = b := by
      intro b
      let x := modMin P hn hc1 hc2 (rev n (s2 b))
      have hs1_eq : s1 (gRank b) = x := nthOf_rankIn (isModStart P) (modMin_isModStart P hn hc1 hc2 _)
      have h1 : Graph.maxMod (Graph.invGraph P.revComp) (s2 b) (rev n x) := by
        have := (maxMod_iff_of_iso (revComp_iso_adj P) _ _).mp (modMin_maxMod P hn hc1 hc2 (rev n (s2 b)))
        rwa [rev_rev] at this
      have h2 : rOf (gRank b) = s2 b := by
        dsimp only [rOf]; rw [hs1_eq]
        exact ((mod_eq_of_maxMod P.revComp hn hc1' hc2' h1).1.symm).trans (isModStart_eq_modMin P.revComp hn hc1' hc2' (nthOf_mem _ _ _))
      apply Fin.ext; dsimp only [fRank]; rw [h2]; exact rankIn_nthOf _ _ _
    have hfeq : fRank j = rev k j := perm_eq_rev_of_anti ⟨fRank, gRank, hfg, hgf⟩ hfRank_dec j
    have hs2_j : s2 (rev k j) = rOf j := by rw [← hfeq]; exact nthOf_rankIn (isModStart P.revComp) (hrOf_st j)
    have hmz' : Graph.maxMod (Graph.invGraph P.revComp) (rev n (s1 j)) (rev n z) :=
      (maxMod_iff_of_iso (revComp_iso_adj P) _ _).mp hmz
    change Graph.maxMod (Graph.invGraph P.revComp) (s2 (rev k j)) (rev n z)
    rw [hs2_j]
    exact Graph.maxMod_trans hc1' hc2' (Graph.maxMod_symm (modMin_maxMod P.revComp hn hc1' hc2' _)) hmz'
  -- Helper B (`symm` alignment): if `P` is connected & co-connected with `hkP : k = finCount (isModStart P)`,
  -- and `ψ` maps block `i` of `σ` to block `πσ i` of `P`, then `P ∘ ψ` maps block `i` of `σ` to block `i` of `P.symm`!
  have hsymm_align : ∀ (P : Perm n) (hc1 : Graph.IsConnected (Graph.invGraph P))
      (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (hkP : k = finCount (isModStart P))
      (ψ : Perm n) (hψ : ∀ u v, σ.invAdj u v = P.invAdj (ψ u) (ψ v)),
      (∀ i : Fin k, Graph.maxMod (Graph.invGraph P)
        (nthOf (isModStart P) (πσ i).val (by rw [← hkP]; exact (πσ i).isLt)) (ψ (sσ i))) →
      let hc1' := (conn_of_iso (graphIso_symm_perm P) hc1 hc2).1
      let hc2' := (conn_of_iso (graphIso_symm_perm P) hc1 hc2).2
      have hkP' : k = finCount (isModStart P.symm) := hkP.trans (numMods_eq_of_iso hn hc1 hc2 hc1' hc2' (symm_iso_adj P))
      ∀ i : Fin k, Graph.maxMod (Graph.invGraph P.symm)
        (nthOf (isModStart P.symm) i.val (by rw [← hkP']; exact i.isLt)) (P (ψ (sσ i))) := by
    intro P hc1 hc2 hkP ψ hψ hψ_mm hc1' hc2' hkP'
    rcases exists_prime_quotient P hn hc1 hc2 with ⟨πP, _, hπP_adj, hπP_mm⟩
    let πP' : Perm k := hkP ▸ πP
    have hπP'_adj : ∀ a b : Fin k, πP'.invAdj a b = P.invAdj
        (nthOf (isModStart P) a.val (by rw [← hkP]; exact a.isLt))
        (nthOf (isModStart P) b.val (by rw [← hkP]; exact b.isLt)) := by
      have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (Q : Perm m2) (a b : Fin m1),
          (h ▸ Q : Perm m1).invAdj a b = Q.invAdj ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩ := by
        intro m1 m2 h Q a b; subst h; rfl
      intro a b; exact (hcast k (finCount (isModStart P)) hkP πP a b).trans (hπP_adj _ _)
    -- Show `πP' = πσ.symm` via `perm_eq_of_invAdj_eq`!
    have hπP'_eq : πP' = πσ.symm := by
      apply perm_eq_of_invAdj_eq
      intro a b
      let i := πσ.symm a; let j := πσ.symm b
      have hia : πσ i = a := apply_symm πσ a
      have hjb : πσ j = b := apply_symm πσ b
      have h1 : πσ.invAdj i j = πP'.invAdj (πσ i) (πσ j) := by
        rw [hπσ_adj i j, hπP'_adj (πσ i) (πσ j), hψ (sσ i) (sσ j)]
        by_cases hij : i = j
        · rw [hij]
          have e1 : P.invAdj (ψ (sσ j)) (ψ (sσ j)) = false := (Graph.invGraph P).irrefl _
          have e2 : P.invAdj (nthOf (isModStart P) (πσ j).val (by rw [← hkP]; exact (πσ j).isLt))
                             (nthOf (isModStart P) (πσ j).val (by rw [← hkP]; exact (πσ j).isLt)) = false := (Graph.invGraph P).irrefl _
          rw [e1, e2]
        · have hne : πσ i ≠ πσ j := fun h => hij (πσ.injective h)
          let si := nthOf (isModStart P) (πσ i).val (by rw [← hkP]; exact (πσ i).isLt)
          let sj := nthOf (isModStart P) (πσ j).val (by rw [← hkP]; exact (πσ j).isLt)
          have hsi_st : isModStart P si = true := nthOf_mem _ _ _
          have hsj_st : isModStart P sj = true := nthOf_mem _ _ _
          have hMi := Graph.maxMod_isProperModule hn hc1 hc2 si
          have hMj := Graph.maxMod_isProperModule hn hc1 hc2 sj
          have hdisj : ¬ Graph.maxMod (Graph.invGraph P) si sj := fun hm => by
            have h := (mod_eq_of_maxMod P hn hc1 hc2 hm).1
            rw [isModStart_eq_modMin P hn hc1 hc2 hsi_st,
                isModStart_eq_modMin P hn hc1 hc2 hsj_st] at h
            apply hne; apply Fin.ext
            have := congrArg (rankIn (isModStart P)) h
            dsimp only [si, sj] at this
            rw [rankIn_nthOf, rankIn_nthOf] at this; exact this
          have hni : ¬ Graph.maxMod (Graph.invGraph P) si (ψ (sσ j)) := fun hm =>
            hdisj (Graph.maxMod_trans hc1 hc2 hm (Graph.maxMod_symm (hψ_mm j)))
          have hnj : ¬ Graph.maxMod (Graph.invGraph P) sj si := fun hm => hdisj (Graph.maxMod_symm hm)
          have e1 : P.invAdj (ψ (sσ j)) (ψ (sσ i)) = P.invAdj (ψ (sσ j)) si :=
            hMi.1 (ψ (sσ i)) si (ψ (sσ j)) (hψ_mm i) (Graph.maxMod_refl hn _) hni
          have e2 : P.invAdj si (ψ (sσ j)) = P.invAdj si sj :=
            hMj.1 (ψ (sσ j)) sj si (hψ_mm j) (Graph.maxMod_refl hn _) hnj
          rw [invAdj_symm P (ψ (sσ i)) (ψ (sσ j)), e1, invAdj_symm P (ψ (sσ j)) si, e2]
      rw [hia, hjb] at h1
      rw [← h1]
      have hsymm := symm_iso_adj πσ i j
      change πσ.invAdj i j = πσ.symm.invAdj (πσ i) (πσ j) at hsymm
      rw [hia, hjb] at hsymm
      exact hsymm
    intro i
    -- `πP (πσ i) = i`!
    have hval_i : (πP ⟨(πσ i).val, by rw [← hkP]; exact (πσ i).isLt⟩).val = i.val := by
      have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (Q : Perm m2) (a : Fin m1),
          ((h ▸ Q : Perm m1) a).val = (Q ⟨a.val, h ▸ a.isLt⟩).val := by
        intro m1 m2 h Q a; subst h; rfl
      have h1 : (πP' (πσ i)).val = (πP ⟨(πσ i).val, hkP ▸ (πσ i).isLt⟩).val := hcast k (finCount (isModStart P)) hkP πP (πσ i)
      rw [hπP'_eq, symm_apply] at h1
      exact h1.symm
    have hm1 := hπP_mm ⟨(πσ i).val, by rw [← hkP]; exact (πσ i).isLt⟩
    have hnth_eq : nthOf (isModStart P.symm) (πP ⟨(πσ i).val, by rw [← hkP]; exact (πσ i).isLt⟩).val
        (by rw [← numMods_eq_of_iso hn hc1 hc2 hc1' hc2' (symm_iso_adj P)]; exact (πP _).isLt) =
        nthOf (isModStart P.symm) i.val (by rw [← hkP']; exact i.isLt) := by
      simp only [hval_i]
    rw [hnth_eq] at hm1
    have hm2 : Graph.maxMod (Graph.invGraph P.symm)
        (P (nthOf (isModStart P) (πσ i).val (by rw [← hkP]; exact (πσ i).isLt)))
        (P (ψ (sσ i))) :=
      (maxMod_iff_of_iso (symm_iso_adj P) _ _).mp (hψ_mm i)
    exact Graph.maxMod_trans hc1' hc2' hm1 hm2
  -- Combine Gallai's 4 symmetries to obtain `τ'` (conjugate to `τ`, `InClass τ'`) and `φ' : GraphIso σ τ'`
  -- mapping block `i` of `σ` into block `i` of `τ'` for EVERY `i : Fin k`!
  have haligned : ∃ (τ' φ' : Perm n),
      Conjugate τ τ' ∧ InClass τ' ∧
      (∀ u v, σ.invAdj u v = τ'.invAdj (φ' u) (φ' v)) ∧
      ∃ (hc1' : Graph.IsConnected (Graph.invGraph τ'))
        (hc2' : Graph.IsConnected (Graph.invGraph τ').compl)
        (hk' : k = finCount (isModStart τ')),
        ∀ i : Fin k, Graph.maxMod (Graph.invGraph τ')
          (nthOf (isModStart τ') i.val (by rw [← hk']; exact i.isLt)) (φ' (sσ i)) := by
    rcases Graph.prime_perm_four_symmetries hπσ_prime hφBar_iso with hid | hrev | hπ | hrevπ
    · -- Case 1: `φBar = id`
      refine ⟨τ, φ, conjugate_refl τ, hτ, hφ, hconnτ, hcconnτ, hk_eq, fun i => ?_⟩
      have h := hφBar_mm i; rw [hid i] at h; exact h
    · -- Case 2: `φBar = rev k` → use `τ.revComp` and `rev n ∘ φ`
      have hrc := conn_of_iso (graphIso_revComp τ) hconnτ hcconnτ
      have hk' : k = finCount (isModStart τ.revComp) := hk_eq.trans (numMods_eq_of_iso hn hconnτ hcconnτ hrc.1 hrc.2 (revComp_iso_adj τ))
      refine ⟨τ.revComp, Perm.comp (rev n) φ, conjugate_revComp τ, inClass_revComp hτ,
        fun u v => by rw [hφ u v]; exact revComp_iso_adj τ (φ u) (φ v), hrc.1, hrc.2, hk', fun i => ?_⟩
      have h := hrev_blocks τ hconnτ hcconnτ hk_eq (φBar i) (φ (sσ i)) (hφBar_mm i)
      rw [hrev i, rev_rev] at h
      exact h
    · -- Case 3: `φBar = πσ` → use `τ.symm` and `τ ∘ φ`
      have hs := conn_of_iso (graphIso_symm_perm τ) hconnτ hcconnτ
      have hk' : k = finCount (isModStart τ.symm) := hk_eq.trans (numMods_eq_of_iso hn hconnτ hcconnτ hs.1 hs.2 (symm_iso_adj τ))
      refine ⟨τ.symm, Perm.comp τ φ, conjugate_symm τ, inClass_symm hτ,
        fun u v => by rw [hφ u v]; exact symm_iso_adj τ (φ u) (φ v), hs.1, hs.2, hk', ?_⟩
      exact hsymm_align τ hconnτ hcconnτ hk_eq φ hφ (fun i => by have h := hφBar_mm i; rw [hπ i] at h; exact h)
    · -- Case 4: `φBar = rev k ∘ πσ` → first `τ1 = τ.revComp`, then `τ2 = τ1.symm`!
      have hrc := conn_of_iso (graphIso_revComp τ) hconnτ hcconnτ
      have hk1 : k = finCount (isModStart τ.revComp) := hk_eq.trans (numMods_eq_of_iso hn hconnτ hcconnτ hrc.1 hrc.2 (revComp_iso_adj τ))
      let φ1 : Perm n := Perm.comp (rev n) φ
      have hφ1 : ∀ u v, σ.invAdj u v = τ.revComp.invAdj (φ1 u) (φ1 v) := fun u v => by
        rw [hφ u v]; exact revComp_iso_adj τ (φ u) (φ v)
      have hφ1_mm : ∀ i : Fin k, Graph.maxMod (Graph.invGraph τ.revComp)
          (nthOf (isModStart τ.revComp) (πσ i).val (by rw [← hk1]; exact (πσ i).isLt)) (φ1 (sσ i)) := fun i => by
        have h := hrev_blocks τ hconnτ hcconnτ hk_eq (φBar i) (φ (sσ i)) (hφBar_mm i)
        rw [hrevπ i, rev_rev] at h; exact h
      have hs := conn_of_iso (graphIso_symm_perm τ.revComp) hrc.1 hrc.2
      have hk2 : k = finCount (isModStart τ.revComp.symm) := hk1.trans (numMods_eq_of_iso hn hrc.1 hrc.2 hs.1 hs.2 (symm_iso_adj τ.revComp))
      refine ⟨τ.revComp.symm, Perm.comp τ.revComp φ1,
        conjugate_trans (conjugate_revComp τ) (conjugate_symm τ.revComp),
        inClass_symm (inClass_revComp hτ),
        fun u v => by rw [hφ1 u v]; exact symm_iso_adj τ.revComp (φ1 u) (φ1 v), hs.1, hs.2, hk2, ?_⟩
      exact hsymm_align τ.revComp hrc.1 hrc.2 hk1 φ1 hφ1 hφ1_mm
  -- Step 3: Now work with aligned `(τ', φ')`, prove `p_i, v_i, m_i` are IDENTICAL in `σ` and `τ'`!
  rcases haligned with ⟨τ', φ', hconj_ττ', hτ', hφ', hconn', hcconn', hk', hφ'_mm⟩
  have hφ'_adj : ∀ u v : Fin n, (Graph.invGraph σ).adj u v = (Graph.invGraph τ').adj (φ' u) (φ' v) := hφ'
  apply conjugate_trans (τ := τ') _ (conjugate_symm_rel hconj_ττ')
  let s' : Fin k → Fin n := fun i => nthOf (isModStart τ') i.val (by rw [← hk']; exact i.isLt)
  have hs'_st : ∀ i : Fin k, isModStart τ' (s' i) = true := fun i => nthOf_mem _ _ _
  -- Block `i` of `σ` and block `i` of `τ'` have the EXACT same size `m i`!
  have hlen_eq : ∀ i : Fin k, modLen σ hn hconn hcconn (sσ i) = modLen τ' hn hconn' hcconn' (s' i) := by
    intro i
    have h1 := mod_spec σ hn hconn hcconn (sσ i)
    have h2 := mod_spec τ' hn hconn' hcconn' (s' i)
    have hcnt : finCount (fun z : Fin n => decide (Graph.maxMod (Graph.invGraph σ) (sσ i) z)) =
                finCount (fun z : Fin n => decide (Graph.maxMod (Graph.invGraph τ') (s' i) z)) :=
      finCount_eq_of_bij _ _ φ' φ'.symm
        (fun z hz => ⟨by
          simp only [decide_eq_true_eq] at hz ⊢
          exact Graph.maxMod_trans hconn' hcconn' (hφ'_mm i) ((maxMod_iff_of_iso hφ'_adj _ _).mp hz), symm_apply φ' z⟩)
        (fun z hz => ⟨by
          simp only [decide_eq_true_eq] at hz ⊢
          have h := Graph.maxMod_trans hconn' hcconn' (Graph.maxMod_symm (hφ'_mm i)) hz
          exact (maxMod_iff_of_iso hφ'_adj _ _).mpr (by rw [apply_symm]; exact h), apply_symm φ' z⟩)
    have hcnt_int : ∀ (a len : Nat), a + len ≤ n →
        finCount (fun z : Fin n => decide (a ≤ z.val ∧ z.val < a + len)) = len := by
      intro a len hle
      have hsp : ∀ z : Fin n, decide (z.val < a + len) = (decide (z.val < a) || decide (a ≤ z.val ∧ z.val < a + len)) := by
        intro z; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have htot := finCount_lt (m := n) (a + len) hle
      rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
      · rw [finCount_lt (m := n) a (by omega)] at htot; omega
      · intro z ⟨ha, hb⟩; simp only [decide_eq_true_eq] at ha hb; omega
    have e1 : finCount (fun z : Fin n => decide (Graph.maxMod (Graph.invGraph σ) (sσ i) z)) =
        modLen σ hn hconn hcconn (sσ i) := by
      rw [finCount_congr _ (fun z : Fin n => decide ((modMin σ hn hconn hcconn (sσ i)).val ≤ z.val ∧
            z.val < (modMin σ hn hconn hcconn (sσ i)).val + modLen σ hn hconn hcconn (sσ i)))
          (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact h1.2.2.2.2.1 z)]
      exact hcnt_int _ _ h1.2.2.1
    have e2 : finCount (fun z : Fin n => decide (Graph.maxMod (Graph.invGraph τ') (s' i) z)) =
        modLen τ' hn hconn' hcconn' (s' i) := by
      rw [finCount_congr _ (fun z : Fin n => decide ((modMin τ' hn hconn' hcconn' (s' i)).val ≤ z.val ∧
            z.val < (modMin τ' hn hconn' hcconn' (s' i)).val + modLen τ' hn hconn' hcconn' (s' i)))
          (fun z => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact h2.2.2.2.2.1 z)]
      exact hcnt_int _ _ h2.2.2.1
    omega
  -- Helper: For ANY connected & co-connected `P` with `hkP : k = finCount (isModStart P)`,
  -- block 0 starts at `0`, block `i + 1` starts at `start i + len i`, and `start (k - 1) + len (k - 1) = n`!
  have hstarts_step : ∀ (P : Perm n) (hc1 : Graph.IsConnected (Graph.invGraph P))
      (hc2 : Graph.IsConnected (Graph.invGraph P).compl) (hkP : k = finCount (isModStart P)),
      let sP : Fin k → Fin n := fun i => nthOf (isModStart P) i.val (by rw [← hkP]; exact i.isLt)
      (∀ (h0 : 0 < k), (sP ⟨0, h0⟩).val = 0) ∧
      (∀ (i : Nat) (hi : i + 1 < k),
        (sP ⟨i + 1, hi⟩).val = (sP ⟨i, by omega⟩).val + modLen P hn hc1 hc2 (sP ⟨i, by omega⟩)) ∧
      (∀ (hk0 : 0 < k), (sP ⟨k - 1, by omega⟩).val + modLen P hn hc1 hc2 (sP ⟨k - 1, by omega⟩) = n) := by
    intro P hc1 hc2 hkP sP
    have h0_st : isModStart P ⟨0, by omega⟩ = true :=
      (isModStart_iff P _).mpr (fun y _ => by simp only [Fin.le_def]; exact Nat.zero_le _)
    have hr0 : rankIn (isModStart P) ⟨0, by omega⟩ = 0 := by
      unfold rankIn
      rw [finCount_congr _ (fun _ => false) (fun y => by simp [Fin.lt_def])]
      simp [finCount]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h := nthOf_rankIn (isModStart P) h0_st
      simp only [hr0] at h
      change (nthOf (isModStart P) 0 _).val = 0
      rw [h]
    · intro i hi
      let a := sP ⟨i, by omega⟩
      let b := sP ⟨i + 1, hi⟩
      have ha_s := mod_spec P hn hc1 hc2 a
      have ha_m : modMin P hn hc1 hc2 a = a :=
        isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem (isModStart P) i (by rw [← hkP]; omega))
      have hb_m : modMin P hn hc1 hc2 b = b :=
        isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem (isModStart P) (i + 1) (by rw [← hkP]; exact hi))
      have hab : a < b :=
        nthOf_lt_nthOf (isModStart P) (by rw [← hkP]; omega) (by rw [← hkP]; exact hi) (by dsimp only; omega)
      -- First, `a.val + len a ≤ b.val` (since `b ∉ block a`)!
      have hle : a.val + modLen P hn hc1 hc2 a ≤ b.val := by
        apply Classical.byContradiction; intro hgt
        have hm : Graph.maxMod (Graph.invGraph P) a b :=
          (ha_s.2.2.2.2.1 b).mpr (by rw [ha_m]; simp only [Fin.lt_def] at hab; omega)
        have h1 := (mod_eq_of_maxMod P hn hc1 hc2 hm).1
        rw [ha_m, hb_m] at h1
        rw [h1] at hab; simp only [Fin.lt_def] at hab; omega
      -- Second, `c := ⟨a.val + len a, _⟩` MUST be a module starter!
      have hc_lt : a.val + modLen P hn hc1 hc2 a < n := by have := b.isLt; omega
      let c : Fin n := ⟨a.val + modLen P hn hc1 hc2 a, hc_lt⟩
      have hc_st : isModStart P c = true := by
        rw [isModStart_iff]
        intro y hcy
        apply Classical.byContradiction; intro hgt
        have hyc : y < c := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
        -- `y < a.val + len a`: either `y ∈ block a` (then `c ∈ block a`, impossible!), or `y < a` (then `a ∈ block c` by contiguity, so `c ∈ block a`, impossible!)
        by_cases hay : a.val ≤ y.val
        · have hma : Graph.maxMod (Graph.invGraph P) a y :=
            (ha_s.2.2.2.2.1 y).mpr (by rw [ha_m]; simp only [Fin.lt_def, c] at hyc; omega)
          have hmc := Graph.maxMod_trans hc1 hc2 hma (Graph.maxMod_symm hcy)
          have := (ha_s.2.2.2.2.1 c).mp hmc; rw [ha_m] at this; dsimp only [c] at this; omega
        · have hya : y < a := by simp only [Fin.lt_def]; omega
          have hac : a < c := by simp only [Fin.lt_def, c]; omega
          have hma := maxMod_pos_contig P hn hc1 hc2 hcy (Graph.maxMod_refl hn c) hya hac
          have hmc := Graph.maxMod_symm hma
          have := (ha_s.2.2.2.2.1 c).mp hmc; rw [ha_m] at this; dsimp only [c] at this; omega
      -- Since `a < c ≤ b` and `c` is a module starter, `i < rankIn c ≤ i + 1`, so `rankIn c = i + 1`, hence `c = b`!
      have hac : a < c := by simp only [Fin.lt_def, c]; omega
      have hr1 : i < rankIn (isModStart P) c := by
        have := rankIn_strict_mono (isModStart P) (nthOf_mem (isModStart P) i (by rw [← hkP]; omega)) hac
        rwa [rankIn_nthOf] at this
      apply Classical.byContradiction; intro hne
      have hcb : c < b := by simp only [Fin.lt_def, c]; dsimp only [a, b] at hle hne ⊢; omega
      have hr2 : rankIn (isModStart P) c < i + 1 := by
        have := rankIn_strict_mono (isModStart P) hc_st hcb
        rwa [rankIn_nthOf] at this
      omega
    · intro hk0
      let a := sP ⟨k - 1, by omega⟩
      have ha_s := mod_spec P hn hc1 hc2 a
      have ha_m : modMin P hn hc1 hc2 a = a :=
        isModStart_eq_modMin P hn hc1 hc2 (nthOf_mem (isModStart P) (k - 1) (by rw [← hkP]; omega))
      apply Classical.byContradiction; intro hne
      have hc_lt : a.val + modLen P hn hc1 hc2 a < n := by
        rw [ha_m] at ha_s; dsimp only [a] at ha_s hne ⊢; omega
      let c : Fin n := ⟨a.val + modLen P hn hc1 hc2 a, hc_lt⟩
      have hc_st : isModStart P c = true := by
        rw [isModStart_iff]
        intro y hcy
        apply Classical.byContradiction; intro hgt
        have hyc : y < c := by simp only [Fin.lt_def, Fin.le_def] at hgt ⊢; omega
        by_cases hay : a.val ≤ y.val
        · have hma : Graph.maxMod (Graph.invGraph P) a y :=
            (ha_s.2.2.2.2.1 y).mpr (by rw [ha_m]; simp only [Fin.lt_def, c] at hyc; omega)
          have hmc := Graph.maxMod_trans hc1 hc2 hma (Graph.maxMod_symm hcy)
          have := (ha_s.2.2.2.2.1 c).mp hmc; rw [ha_m] at this; dsimp only [c] at this; omega
        · have hya : y < a := by simp only [Fin.lt_def]; omega
          have hac : a < c := by simp only [Fin.lt_def, c]; omega
          have hma := maxMod_pos_contig P hn hc1 hc2 hcy (Graph.maxMod_refl hn c) hya hac
          have := (ha_s.2.2.2.2.1 c).mp (Graph.maxMod_symm hma); rw [ha_m] at this; dsimp only [c] at this; omega
      have hac : a < c := by simp only [Fin.lt_def, c]; omega
      have hr1 : k - 1 < rankIn (isModStart P) c := by
        have := rankIn_strict_mono (isModStart P) (nthOf_mem (isModStart P) (k - 1) (by rw [← hkP]; omega)) hac
        rwa [rankIn_nthOf] at this
      have hr2 : rankIn (isModStart P) c < k := by rw [hkP]; exact rankIn_lt_finCount _ hc_st
      omega
  -- By induction on `i`, `sσ i = s' i` for ALL `i : Fin k`!
  have hstσ := hstarts_step σ hconn hcconn rfl
  have hstτ' := hstarts_step τ' hconn' hcconn' hk'
  have hs_eq : ∀ i : Fin k, sσ i = s' i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => apply Fin.ext; rw [hstσ.1 hi, hstτ'.1 hi]
    | succ i ih_i =>
      apply Fin.ext
      have h1 := congrArg Fin.val (ih_i (by omega))
      have h2 := hlen_eq ⟨i, by omega⟩
      have h3 := hstσ.2.1 i hi
      have h4 := hstτ'.2.1 i hi
      change (sσ ⟨i + 1, hi⟩).val = (s' ⟨i + 1, hi⟩).val
      dsimp only [sσ, s'] at h1 h2 ⊢
      dsimp only at h3 h4
      omega
  -- Next, show `quotPerm σ = quotPerm τ'` AND `modValMin σ (sσ i) = modValMin τ' (s' i)` for ALL `i : Fin k`!
  rcases exists_prime_quotient τ' hn hconn' hcconn' with ⟨πτ'', _, hπτ''_adj, hπτ''_mm⟩
  let πτ''' : Perm k := hk' ▸ πτ''
  have hπτ'''_adj : ∀ a b : Fin k, πτ'''.invAdj a b = τ'.invAdj (s' a) (s' b) := by
    have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (Q : Perm m2) (a b : Fin m1),
        (h ▸ Q : Perm m1).invAdj a b = Q.invAdj ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩ := by
      intro m1 m2 h Q a b; subst h; rfl
    intro a b; exact (hcast k (finCount (isModStart τ')) hk' πτ'' a b).trans (hπτ''_adj _ _)
  have hπ_same : πσ = πτ''' := by
    apply perm_eq_of_invAdj_eq
    intro a b
    rw [hπσ_adj a b, hπτ'''_adj a b, hφ' (sσ a) (sσ b)]
    by_cases hab : a = b
    · subst hab
      have e1 : τ'.invAdj (φ' (sσ a)) (φ' (sσ a)) = false := (Graph.invGraph τ').irrefl _
      have e2 : τ'.invAdj (s' a) (s' a) = false := (Graph.invGraph τ').irrefl _
      rw [e1, e2]
    · have hMa := Graph.maxMod_isProperModule hn hconn' hcconn' (s' a)
      have hMb := Graph.maxMod_isProperModule hn hconn' hcconn' (s' b)
      have hdisj : ¬ Graph.maxMod (Graph.invGraph τ') (s' a) (s' b) := fun hm => by
        have h := (mod_eq_of_maxMod τ' hn hconn' hcconn' hm).1
        rw [isModStart_eq_modMin τ' hn hconn' hcconn' (hs'_st a),
            isModStart_eq_modMin τ' hn hconn' hcconn' (hs'_st b)] at h
        apply hab; apply Fin.ext
        have := congrArg (rankIn (isModStart τ')) h
        dsimp only [s'] at this
        rw [rankIn_nthOf, rankIn_nthOf] at this; exact this
      have hna : ¬ Graph.maxMod (Graph.invGraph τ') (s' a) (φ' (sσ b)) := fun hm =>
        hdisj (Graph.maxMod_trans hconn' hcconn' hm (Graph.maxMod_symm (hφ'_mm b)))
      have hnb : ¬ Graph.maxMod (Graph.invGraph τ') (s' b) (s' a) := fun hm => hdisj (Graph.maxMod_symm hm)
      have e1 : τ'.invAdj (φ' (sσ b)) (φ' (sσ a)) = τ'.invAdj (φ' (sσ b)) (s' a) :=
        hMa.1 (φ' (sσ a)) (s' a) (φ' (sσ b)) (hφ'_mm a) (Graph.maxMod_refl hn _) hna
      have e2 : τ'.invAdj (s' a) (φ' (sσ b)) = τ'.invAdj (s' a) (s' b) :=
        hMb.1 (φ' (sσ b)) (s' b) (s' a) (hφ'_mm b) (Graph.maxMod_refl hn _) hnb
      rw [invAdj_symm τ' (φ' (sσ a)) (φ' (sσ b)), e1, invAdj_symm τ' (φ' (sσ b)) (s' a), e2]
  -- Apply `hstarts_step` to `σ.symm` and `τ'.symm` to deduce `modValMin σ (sσ i) = modValMin τ' (s' i)`!
  have hcsσ := conn_of_iso (graphIso_symm_perm σ) hconn hcconn
  have hcsτ' := conn_of_iso (graphIso_symm_perm τ') hconn' hcconn'
  have hk_sσ : k = finCount (isModStart σ.symm) := numMods_eq_of_iso hn hconn hcconn hcsσ.1 hcsσ.2 (symm_iso_adj σ)
  have hk_sτ' : k = finCount (isModStart τ'.symm) := hk'.trans (numMods_eq_of_iso hn hconn' hcconn' hcsτ'.1 hcsτ'.2 (symm_iso_adj τ'))
  let svσ : Fin k → Fin n := fun j => nthOf (isModStart σ.symm) j.val (by rw [← hk_sσ]; exact j.isLt)
  let svτ' : Fin k → Fin n := fun j => nthOf (isModStart τ'.symm) j.val (by rw [← hk_sτ']; exact j.isLt)
  -- For any `P`, `modValMin P (sP i) = (nthOf (isModStart P.symm) (πP i)).val` AND `modLen P.symm (nthOf ... (πP i)) = modLen P (sP i)`!
  have hval_start_eq : ∀ (P : Perm n) (hc1 : Graph.IsConnected (Graph.invGraph P))
      (hc2 : Graph.IsConnected (Graph.invGraph P).compl)
      (hcs1 : Graph.IsConnected (Graph.invGraph P.symm))
      (hcs2 : Graph.IsConnected (Graph.invGraph P.symm).compl)
      (x y : Fin n),
      isModStart P.symm y = true →
      Graph.maxMod (Graph.invGraph P.symm) y (P x) →
      y.val = modValMin P hn hc1 hc2 x ∧ modLen P.symm hn hcs1 hcs2 y = modLen P hn hc1 hc2 x := by
    intro P hc1 hc2 hcs1 hcs2 x y hy_st hmy
    have hP := mod_spec P hn hc1 hc2 x
    have hS := mod_spec P.symm hn hcs1 hcs2 y
    have hy_m := isModStart_eq_modMin P.symm hn hcs1 hcs2 hy_st
    have hiff : ∀ w : Fin n,
        (y.val ≤ w.val ∧ w.val < y.val + modLen P.symm hn hcs1 hcs2 y) ↔
        (modValMin P hn hc1 hc2 x ≤ w.val ∧ w.val < modValMin P hn hc1 hc2 x + modLen P hn hc1 hc2 x) := by
      intro w
      have hSw := hS.2.2.2.2.1 w
      rw [hy_m] at hSw
      rw [← hSw]
      have h1 : Graph.maxMod (Graph.invGraph P.symm) y w ↔ Graph.maxMod (Graph.invGraph P.symm) (P x) w :=
        ⟨fun h => Graph.maxMod_trans hcs1 hcs2 (Graph.maxMod_symm hmy) h,
         fun h => Graph.maxMod_trans hcs1 hcs2 hmy h⟩
      rw [h1, ← apply_symm P w, ← maxMod_iff_of_iso (symm_iso_adj P) x (P.symm w), hP.2.2.2.2.1 (P.symm w),
          hP.2.2.2.2.2.2.2 (P.symm w), apply_symm]
    have hSle : y.val + modLen P.symm hn hcs1 hcs2 y ≤ n := by have h := hS.2.2.1; rwa [hy_m] at h
    have e1 := (hiff y).mp (by omega)
    have e2 := (hiff ⟨modValMin P hn hc1 hc2 x, by omega⟩).mpr (by dsimp only; omega)
    have e3 := (hiff ⟨y.val + modLen P.symm hn hcs1 hcs2 y - 1, by omega⟩).mp (by dsimp only; omega)
    have e4 := (hiff ⟨modValMin P hn hc1 hc2 x + modLen P hn hc1 hc2 x - 1, by omega⟩).mpr (by dsimp only; omega)
    dsimp only at e2 e3 e4
    exact ⟨by omega, by omega⟩
  have hsv_len : ∀ j : Fin k, modLen σ.symm hn hcsσ.1 hcsσ.2 (svσ j) = modLen τ'.symm hn hcsτ'.1 hcsτ'.2 (svτ' j) := by
    intro j
    let i := πσ.symm j
    have hij : πσ i = j := apply_symm πσ j
    have h1 := hval_start_eq σ hconn hcconn hcsσ.1 hcsσ.2 (sσ i) (svσ j) (nthOf_mem _ _ _)
      (by have h := hπσ_mm i; rw [hij] at h; exact h)
    have hval_j : (πτ'' ⟨i.val, by rw [← hk']; exact i.isLt⟩).val = j.val := by
      have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (Q : Perm m2) (a : Fin m1),
          ((h ▸ Q : Perm m1) a).val = (Q ⟨a.val, h ▸ a.isLt⟩).val := by
        intro m1 m2 h Q a; subst h; rfl
      have hc : (πτ''' i).val = (πτ'' ⟨i.val, hk' ▸ i.isLt⟩).val := hcast k (finCount (isModStart τ')) hk' πτ'' i
      rw [← hπ_same, hij] at hc; exact hc.symm
    have hmτ' : Graph.maxMod (Graph.invGraph τ'.symm) (svτ' j) (τ' (s' i)) := by
      have h := hπτ''_mm ⟨i.val, by rw [← hk']; exact i.isLt⟩
      have heq : nthOf (isModStart τ'.symm) (πτ'' ⟨i.val, by rw [← hk']; exact i.isLt⟩).val
          (by rw [← numMods_eq_of_iso hn hconn' hcconn' hcsτ'.1 hcsτ'.2 (symm_iso_adj τ')]; exact (πτ'' _).isLt) = svτ' j := by
        dsimp only [svτ']; simp only [hval_j]
      rw [heq] at h; exact h
    have h2 := hval_start_eq τ' hconn' hcconn' hcsτ'.1 hcsτ'.2 (s' i) (svτ' j) (nthOf_mem _ _ _) hmτ'
    rw [h1.2, h2.2, hlen_eq i]
  have hst_sσ := hstarts_step σ.symm hcsσ.1 hcsσ.2 hk_sσ
  have hst_sτ' := hstarts_step τ'.symm hcsτ'.1 hcsτ'.2 hk_sτ'
  have hsv_eq : ∀ j : Fin k, svσ j = svτ' j := by
    intro ⟨j, hj⟩
    induction j with
    | zero => apply Fin.ext; rw [hst_sσ.1 hj, hst_sτ'.1 hj]
    | succ j ih_j =>
      apply Fin.ext
      have h1 := congrArg Fin.val (ih_j (by omega))
      have h2 := hsv_len ⟨j, by omega⟩
      have h3 := hst_sσ.2.1 j hj
      have h4 := hst_sτ'.2.1 j hj
      change (svσ ⟨j + 1, hj⟩).val = (svτ' ⟨j + 1, hj⟩).val
      dsimp only [svσ, svτ'] at h1 h2 ⊢
      dsimp only at h3 h4
      omega
  have hv_eq : ∀ i : Fin k, modValMin σ hn hconn hcconn (sσ i) = modValMin τ' hn hconn' hcconn' (s' i) := by
    intro i
    let j := πσ i
    have h1 := (hval_start_eq σ hconn hcconn hcsσ.1 hcsσ.2 (sσ i) (svσ j) (nthOf_mem _ _ _) (hπσ_mm i)).1
    have hval_j : (πτ'' ⟨i.val, by rw [← hk']; exact i.isLt⟩).val = j.val := by
      have hcast : ∀ (m1 m2 : Nat) (h : m1 = m2) (Q : Perm m2) (a : Fin m1),
          ((h ▸ Q : Perm m1) a).val = (Q ⟨a.val, h ▸ a.isLt⟩).val := by
        intro m1 m2 h Q a; subst h; rfl
      have hc : (πτ''' i).val = (πτ'' ⟨i.val, hk' ▸ i.isLt⟩).val := hcast k (finCount (isModStart τ')) hk' πτ'' i
      rw [← hπ_same] at hc; exact hc.symm
    have hmτ' : Graph.maxMod (Graph.invGraph τ'.symm) (svτ' j) (τ' (s' i)) := by
      have h := hπτ''_mm ⟨i.val, by rw [← hk']; exact i.isLt⟩
      have heq : nthOf (isModStart τ'.symm) (πτ'' ⟨i.val, by rw [← hk']; exact i.isLt⟩).val
          (by rw [← numMods_eq_of_iso hn hconn' hcconn' hcsτ'.1 hcsτ'.2 (symm_iso_adj τ')]; exact (πτ'' _).isLt) = svτ' j := by
        dsimp only [svτ']; simp only [hval_j]
      rw [heq] at h; exact h
    have h2 := (hval_start_eq τ' hconn' hcconn' hcsτ'.1 hcsτ'.2 (s' i) (svτ' j) (nthOf_mem _ _ _) hmτ').1
    rw [← h1, ← h2, hsv_eq j]
  -- Step 4: Package common block parameters `P_i, V_i, M_i` and prove `GraphIso A_i B_i`!
  let bP (i : Fin k) : Nat := (sσ i).val
  let bV (i : Fin k) : Nat := modValMin σ hn hconn hcconn (sσ i)
  let bM (i : Fin k) : Nat := modLen σ hn hconn hcconn (sσ i)
  have hblk_σ : ∀ i : Fin k, IsBlock σ (bP i) (bV i) (bM i) := fun i => by
    have h := (mod_spec σ hn hconn hcconn (sσ i)).2.2.2.2.2
    rwa [isModStart_eq_modMin σ hn hconn hcconn (hsσ_st i)] at h
  have hblk_τ' : ∀ i : Fin k, IsBlock τ' (bP i) (bV i) (bM i) := fun i => by
    have h := (mod_spec τ' hn hconn' hcconn' (s' i)).2.2.2.2.2
    rw [isModStart_eq_modMin τ' hn hconn' hcconn' (hs'_st i), ← hv_eq i, ← hlen_eq i, ← hs_eq i] at h
    exact h
  have hbM_bounds : ∀ i : Fin k, 0 < bM i ∧ bM i < n := fun i =>
    ⟨(mod_spec σ hn hconn hcconn (sσ i)).1, (mod_spec σ hn hconn hcconn (sσ i)).2.1⟩
  have hblk_iso : ∀ i : Fin k,
      GraphIso (restrictBlock σ (hblk_σ i)) (restrictBlock τ' (hblk_τ' i)) := by
    intro i
    have hφ_in : ∀ u : Fin (bM i), bP i ≤ (φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩).val ∧
        (φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩).val < bP i + bM i := by
      intro u
      let x : Fin n := ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩
      have hm1 : Graph.maxMod (Graph.invGraph σ) (sσ i) x := by
        have h := (mod_spec σ hn hconn hcconn (sσ i)).2.2.2.2.1 x
        rw [isModStart_eq_modMin σ hn hconn hcconn (hsσ_st i)] at h
        exact h.mpr (by change bP i ≤ bP i + u.val ∧ bP i + u.val < bP i + bM i; have := u.isLt; omega)
      have hm2 := Graph.maxMod_trans hconn' hcconn' (hφ'_mm i) ((maxMod_iff_of_iso hφ'_adj _ _).mp hm1)
      have h := (mod_spec τ' hn hconn' hcconn' (s' i)).2.2.2.2.1 (φ' x)
      rw [isModStart_eq_modMin τ' hn hconn' hcconn' (hs'_st i)] at h
      have h1 := h.mp hm2
      rw [← hlen_eq i, ← hs_eq i] at h1
      exact h1
    have hφinv_in : ∀ v : Fin (bM i), bP i ≤ (φ'.symm ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩).val ∧
        (φ'.symm ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩).val < bP i + bM i := by
      intro v
      let y : Fin n := ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩
      have hm1 : Graph.maxMod (Graph.invGraph τ') (s' i) y := by
        have h := (mod_spec τ' hn hconn' hcconn' (s' i)).2.2.2.2.1 y
        rw [isModStart_eq_modMin τ' hn hconn' hcconn' (hs'_st i)] at h
        exact h.mpr (by rw [← hlen_eq i, ← hs_eq i]; change bP i ≤ bP i + v.val ∧ bP i + v.val < bP i + bM i; have := v.isLt; omega)
      have hm2 : Graph.maxMod (Graph.invGraph σ) (sσ i) (φ'.symm y) :=
        (maxMod_iff_of_iso hφ'_adj _ _).mpr (by
          rw [apply_symm]
          exact Graph.maxMod_trans hconn' hcconn' (Graph.maxMod_symm (hφ'_mm i)) hm1)
      have h := (mod_spec σ hn hconn hcconn (sσ i)).2.2.2.2.1 (φ'.symm y)
      rw [isModStart_eq_modMin σ hn hconn hcconn (hsσ_st i)] at h
      exact h.mp hm2
    let ψ : Perm (bM i) := {
      toFun := fun u => ⟨(φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩).val - bP i, by have := hφ_in u; omega⟩
      invFun := fun v => ⟨(φ'.symm ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩).val - bP i, by have := hφinv_in v; omega⟩
      left_inv := fun u => by
        apply Fin.ext; dsimp only; have := hφ_in u
        have hmk : (⟨bP i + ((φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩).val - bP i), by omega⟩ : Fin n) =
            φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
        rw [hmk, symm_apply]; dsimp only; omega
      right_inv := fun v => by
        apply Fin.ext; dsimp only; have := hφinv_in v
        have hmk : (⟨bP i + ((φ'.symm ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩).val - bP i), by omega⟩ : Fin n) =
            φ'.symm ⟨bP i + v.val, by have := (hblk_τ' i).1; have := v.isLt; omega⟩ := by apply Fin.ext; dsimp only; omega
        rw [hmk, apply_symm]; dsimp only; omega
    }
    refine ⟨ψ, fun u v => ?_⟩
    rw [restrictBlock_invAdj (hblk_σ i) u v, restrictBlock_invAdj (hblk_τ' i) (ψ u) (ψ v), hφ']
    have hmk1 : (⟨bP i + (ψ u).val, by have := (hblk_τ' i).1; have := (ψ u).isLt; omega⟩ : Fin n) =
        φ' ⟨bP i + u.val, by have := (hblk_σ i).1; have := u.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [ψ]; have := hφ_in u; omega
    have hmk2 : (⟨bP i + (ψ v).val, by have := (hblk_τ' i).1; have := (ψ v).isLt; omega⟩ : Fin n) =
        φ' ⟨bP i + v.val, by have := (hblk_σ i).1; have := v.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [ψ]; have := hφ_in v; omega
    rw [hmk1, hmk2]
  -- Step 5: **THE MIRACLE LEMMA** — For every `i : Fin k`, replacing block `i` in ANY `ρ : Perm n`
  -- matching `σ` on block `i` (`IsBlock ρ (bP i) (bV i) (bM i)` with `restrictBlock ρ = A_i`)
  -- by `B_i := restrictBlock τ' (hblk_τ' i)` produces a CONJUGATE permutation!
  have hmiracle : ∀ (i : Fin k) (ρ : Perm n) (hblk_ρ : IsBlock ρ (bP i) (bV i) (bM i)),
      restrictBlock ρ hblk_ρ = restrictBlock σ (hblk_σ i) →
      Conjugate ρ (replaceBlock ρ hblk_ρ (restrictBlock τ' (hblk_τ' i))) := by
    intro i ρ hblk_ρ hA_eq
    let A := restrictBlock σ (hblk_σ i)
    let B := restrictBlock τ' (hblk_τ' i)
    let p := bP i; let v := bV i; let m := bM i
    have hA_eq' : restrictBlock ρ hblk_ρ = A := hA_eq
    have hblk_ρ' : IsBlock ρ p v m := hblk_ρ
    have hiso_i : GraphIso A B := hblk_iso i
    by_cases hmono : (∀ a b : Fin m, a < b → A a < A b) ∨ (∀ a b : Fin m, a < b → A b < A a)
    · -- Monotone block: `A = B`, so `replaceBlock ρ hblk_ρ B = ρ`!
      have hAB : A = B := perm_eq_of_monotone_graphIso hiso_i hmono
      have hrep_id : replaceBlock ρ hblk_ρ B = ρ := by
        have hfun : ∀ x : Fin n, replaceBlock ρ hblk_ρ B x = ρ x := fun x => by
          by_cases hx : p ≤ x.val ∧ x.val < p + m
          · apply Fin.ext
            rw [replaceBlock_of_mem hblk_ρ B hx, ← hAB, ← hA_eq']
            have h := restrictBlock_val hblk_ρ ⟨x.val - p, by omega⟩
            have hmk : (⟨p + (x.val - p), by have := hblk_ρ.1; omega⟩ : Fin n) = x := by apply Fin.ext; dsimp only; omega
            rw [hmk] at h; exact h.symm
          · exact replaceBlock_of_not_mem hblk_ρ B hx
        cases hR : replaceBlock ρ hblk_ρ B with | mk f1 g1 l1 r1 =>
        cases ρ with | mk f2 g2 l2 r2 =>
        have hfeq : f1 = f2 := funext fun x => by have := hfun x; rw [hR] at this; exact this
        subst hfeq
        have hgeq : g1 = g2 := funext fun y => by
          have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
        subst hgeq; rfl
      rw [hrep_id]; exact conjugate_refl ρ
    · -- Non-monotone block: contains BOTH a `12` (`a1 < b1, A a1 < A b1`) and a `21` (`a2 < b2, A b2 < A a2`)!
      have hhas12 : ∃ a1 b1 : Fin m, a1 < b1 ∧ A a1 < A b1 := by
        apply Classical.byContradiction; intro hno
        apply hmono; right; intro a b hab
        apply Classical.byContradiction; intro hge
        have hne : (A a).val ≠ (A b).val := fun h => by
          have := congrArg Fin.val (A.injective (Fin.ext h)); simp only [Fin.lt_def] at hab; omega
        exact hno ⟨a, b, hab, by simp only [Fin.lt_def] at hge ⊢; omega⟩
      have hhas21 : ∃ a2 b2 : Fin m, a2 < b2 ∧ A b2 < A a2 := by
        apply Classical.byContradiction; intro hno
        apply hmono; left; intro a b hab
        apply Classical.byContradiction; intro hge
        have hne : (A a).val ≠ (A b).val := fun h => by
          have := congrArg Fin.val (A.injective (Fin.ext h)); simp only [Fin.lt_def] at hab; omega
        exact hno ⟨a, b, hab, by simp only [Fin.lt_def] at hge ⊢; omega⟩
      rcases hhas12 with ⟨a1, b1, hab1, hAab1⟩
      rcases hhas21 with ⟨a2, b2, hab2, hAab2⟩
      -- Exact counting identity for ANY `P : Perm n` with `IsBlock P p v m`:
      -- `p + finCount (SE P) = v + finCount (NW P)`!
      let NW (P : Perm n) : Fin n → Bool := fun z => decide (z.val < p ∧ v + m ≤ (P z).val)
      let SE (P : Perm n) : Fin n → Bool := fun z => decide (p + m ≤ z.val ∧ (P z).val < v)
      have hcount_id : ∀ (P : Perm n), IsBlock P p v m →
          p + finCount (SE P) = v + finCount (NW P) := by
        intro P hblkP
        let SW : Fin n → Bool := fun z => decide (z.val < p ∧ (P z).val < v)
        have hP1 : p = finCount (NW P) + finCount SW := by
          have hsp : ∀ z : Fin n, decide (z.val < p) = (NW P z || SW z) := fun z => by
            apply Bool.eq_iff_iff.mpr
            simp only [NW, SW, Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · intro hz
              have hout : ¬ (v ≤ (P z).val ∧ (P z).val < v + m) := fun h => by
                have := (hblkP.2.2 z).mpr h; omega
              omega
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          have htot := finCount_lt (m := n) p (by have := hblkP.1; omega)
          rw [finCount_congr _ _ hsp, finCount_or_disjoint] at htot
          · exact htot.symm
          · intro z ⟨h1, h2⟩; simp only [NW, SW, decide_eq_true_eq] at h1 h2; omega
        have hP2 : v = finCount SW + finCount (SE P) := by
          have hsp : ∀ z : Fin n, decide ((P z).val < v) = (SW z || SE P z) := fun z => by
            apply Bool.eq_iff_iff.mpr
            simp only [SE, SW, Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · intro hz
              have hout : ¬ (p ≤ z.val ∧ z.val < p + m) := fun h => by
                have := (hblkP.2.2 z).mp h; omega
              omega
            · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
          have hbij := finCount_eq_of_bij (fun z : Fin n => decide ((P z).val < v))
            (fun w : Fin n => decide (w.val < v)) P P.symm
            (fun z hz => ⟨hz, symm_apply P z⟩)
            (fun w hw => ⟨by simpa [apply_symm] using hw, apply_symm P w⟩)
          rw [finCount_lt (m := n) v (by have := hblkP.2.1; omega)] at hbij
          rw [finCount_congr _ _ hsp, finCount_or_disjoint] at hbij
          · exact hbij.symm
          · intro z ⟨h1, h2⟩; simp only [SE, SW, decide_eq_true_eq] at h1 h2; omega
        omega
      -- Helper: If a predicate `Q : Fin n → Bool` satisfies `∀ x y, Q x = true → Q y = true → x = y`, then `finCount Q ≤ 1`!
      have hcnt_le1 : ∀ Q : Fin n → Bool, (∀ x y : Fin n, Q x = true → Q y = true → x = y) → finCount Q ≤ 1 := by
        intro Q huniq
        by_cases hex : ∃ a : Fin n, Q a = true
        · rcases hex with ⟨a, ha⟩
          have hq : ∀ x : Fin n, Q x = decide (x = a) := fun x => by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            exact ⟨fun hx => huniq x a hx ha, fun h => h ▸ ha⟩
          rw [finCount_congr _ _ hq, finCount_eq_single]; exact Nat.le_refl 1
        · have hq : ∀ x : Fin n, Q x = false := fun x => by
            cases h : Q x; rfl; exact absurd ⟨x, h⟩ hex
          rw [finCount_congr _ _ hq]; simp [finCount]
      -- Bound `finCount (NW σ) ≤ 1`!
      have hNW_le1 : finCount (NW σ) ≤ 1 := by
        apply hcnt_le1 (NW σ)
        intro x y hx hy
        simp only [NW, decide_eq_true_eq] at hx hy
        apply Classical.byContradiction; intro hne
        have hord : (x < y) ∨ (y < x) := by
          have : x.val ≠ y.val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def]; omega
        have h2NW : ∀ u w : Fin n, u < w → u.val < p → w.val < p → v + m ≤ (σ u).val → v + m ≤ (σ w).val → False := by
          intro u w huw hup hwp hσu hσw
          have hne_v : (σ u).val ≠ (σ w).val := fun h => by
            have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at huw; omega
          by_cases hlt : σ u < σ w
          · -- `u < w < p + a2 < p + b2` gives `3421`!
            have ha2 : (σ ⟨p + a2.val, by have := (hblk_σ i).1; have := a2.isLt; omega⟩).val = v + (A a2).val :=
              restrictBlock_val (hblk_σ i) a2
            have hb2 : (σ ⟨p + b2.val, by have := (hblk_σ i).1; have := b2.isLt; omega⟩).val = v + (A b2).val :=
              restrictBlock_val (hblk_σ i) b2
            exact hσ.1 ⟨u, w, ⟨p + a2.val, by have := (hblk_σ i).1; have := a2.isLt; omega⟩,
              ⟨p + b2.val, by have := (hblk_σ i).1; have := b2.isLt; omega⟩,
              huw, by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def] at hab2 ⊢; omega,
              by simp only [Fin.lt_def] at hAab2 ⊢; omega,
              by simp only [Fin.lt_def]; have := (A a2).isLt; omega, hlt⟩
          · -- `u < w < p + a1 < p + b1` gives `4312`!
            have ha1 : (σ ⟨p + a1.val, by have := (hblk_σ i).1; have := a1.isLt; omega⟩).val = v + (A a1).val :=
              restrictBlock_val (hblk_σ i) a1
            have hb1 : (σ ⟨p + b1.val, by have := (hblk_σ i).1; have := b1.isLt; omega⟩).val = v + (A b1).val :=
              restrictBlock_val (hblk_σ i) b1
            exact hσ.2 ⟨u, w, ⟨p + a1.val, by have := (hblk_σ i).1; have := a1.isLt; omega⟩,
              ⟨p + b1.val, by have := (hblk_σ i).1; have := b1.isLt; omega⟩,
              huw, by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def] at hab1 ⊢; omega,
              by simp only [Fin.lt_def] at hAab1 ⊢; omega,
              by simp only [Fin.lt_def]; have := (A b1).isLt; omega,
              by simp only [Fin.lt_def] at hlt ⊢; omega⟩
        rcases hord with hxy | hyx
        · exact h2NW x y hxy hx.1 hy.1 hx.2 hy.2
        · exact h2NW y x hyx hy.1 hx.1 hy.2 hx.2
      -- Bound `finCount (SE σ) ≤ 1`!
      have hSE_le1 : finCount (SE σ) ≤ 1 := by
        apply hcnt_le1 (SE σ)
        intro x y hx hy
        simp only [SE, decide_eq_true_eq] at hx hy
        apply Classical.byContradiction; intro hne
        have hord : (x < y) ∨ (y < x) := by
          have : x.val ≠ y.val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def]; omega
        have h2SE : ∀ u w : Fin n, u < w → p + m ≤ u.val → p + m ≤ w.val → (σ u).val < v → (σ w).val < v → False := by
          intro u w huw hpu hpw hσu hσw
          have hne_v : (σ u).val ≠ (σ w).val := fun h => by
            have := congrArg Fin.val (σ.injective (Fin.ext h)); simp only [Fin.lt_def] at huw; omega
          by_cases hlt : σ u < σ w
          · -- `p + a2 < p + b2 < u < w` gives `4312`!
            have ha2 : (σ ⟨p + a2.val, by have := (hblk_σ i).1; have := a2.isLt; omega⟩).val = v + (A a2).val :=
              restrictBlock_val (hblk_σ i) a2
            have hb2 : (σ ⟨p + b2.val, by have := (hblk_σ i).1; have := b2.isLt; omega⟩).val = v + (A b2).val :=
              restrictBlock_val (hblk_σ i) b2
            exact hσ.2 ⟨⟨p + a2.val, by have := (hblk_σ i).1; have := a2.isLt; omega⟩,
              ⟨p + b2.val, by have := (hblk_σ i).1; have := b2.isLt; omega⟩, u, w,
              by simp only [Fin.lt_def] at hab2 ⊢; omega,
              by simp only [Fin.lt_def]; have := b2.isLt; omega, huw,
              hlt, by simp only [Fin.lt_def]; omega,
              by simp only [Fin.lt_def] at hAab2 ⊢; omega⟩
          · -- `p + a1 < p + b1 < u < w` gives `3421`!
            have ha1 : (σ ⟨p + a1.val, by have := (hblk_σ i).1; have := a1.isLt; omega⟩).val = v + (A a1).val :=
              restrictBlock_val (hblk_σ i) a1
            have hb1 : (σ ⟨p + b1.val, by have := (hblk_σ i).1; have := b1.isLt; omega⟩).val = v + (A b1).val :=
              restrictBlock_val (hblk_σ i) b1
            exact hσ.1 ⟨⟨p + a1.val, by have := (hblk_σ i).1; have := a1.isLt; omega⟩,
              ⟨p + b1.val, by have := (hblk_σ i).1; have := b1.isLt; omega⟩, u, w,
              by simp only [Fin.lt_def] at hab1 ⊢; omega,
              by simp only [Fin.lt_def]; have := b1.isLt; omega, huw,
              by simp only [Fin.lt_def] at hlt ⊢; omega,
              by simp only [Fin.lt_def]; omega,
              by simp only [Fin.lt_def] at hAab1 ⊢; omega⟩
        rcases hord with hxy | hyx
        · exact h2SE x y hxy hx.1 hy.1 hx.2 hy.2
        · exact h2SE y x hyx hy.1 hx.1 hy.2 hx.2
      -- Lower bound `1 ≤ finCount (NW σ) + finCount (SE σ)` from connectivity of `invGraph σ`!
      have hNW_SE_pos : 1 ≤ finCount (NW σ) + finCount (SE σ) := by
        have hprop := (Graph.maxMod_isProperModule hn hconn hcconn (sσ i)).2.2
        rcases hprop with ⟨w0, hnw0⟩
        -- Walk from `sσ i` to `w0`: find the FIRST edge leaving `maxMod (invGraph σ) (sσ i)`!
        have hex_edge : ∃ u w : Fin n, Graph.maxMod (Graph.invGraph σ) (sσ i) u ∧
            ¬ Graph.maxMod (Graph.invGraph σ) (sσ i) w ∧ σ.invAdj u w = true := by
          have hwalk : ∀ z : Fin n, (Graph.invGraph σ).Reach (sσ i) z →
              ¬ Graph.maxMod (Graph.invGraph σ) (sσ i) z →
              ∃ u w : Fin n, Graph.maxMod (Graph.invGraph σ) (sσ i) u ∧
                ¬ Graph.maxMod (Graph.invGraph σ) (sσ i) w ∧ σ.invAdj u w = true := by
            intro z hr
            induction hr with
            | refl => intro h; exact absurd (Graph.maxMod_refl hn (sσ i)) h
            | @step u w hru hadj ih' =>
              intro hnw
              by_cases hu : Graph.maxMod (Graph.invGraph σ) (sσ i) u
              · exact ⟨u, w, hu, hnw, hadj⟩
              · exact ih' hu
          exact hwalk w0 (hconn (sσ i) w0) hnw0
        rcases hex_edge with ⟨u, w, hu, hnw, hadj⟩
        have hspec := mod_spec σ hn hconn hcconn (sσ i)
        have hmin := isModStart_eq_modMin σ hn hconn hcconn (hsσ_st i)
        have hu_in : p ≤ u.val ∧ u.val < p + m := by have := (hspec.2.2.2.2.1 u).mp hu; rwa [hmin] at this
        have hu_val : v ≤ (σ u).val ∧ (σ u).val < v + m := ((hblk_σ i).2.2 u).mp hu_in
        have hw_out : ¬ (p ≤ w.val ∧ w.val < p + m) := fun h => hnw ((hspec.2.2.2.2.1 w).mpr (by rw [hmin]; exact h))
        have hw_vout : ¬ (v ≤ (σ w).val ∧ (σ w).val < v + m) := fun h => hw_out (((hblk_σ i).2.2 w).mpr h)
        simp only [invAdj, decide_eq_true_eq, Fin.lt_def] at hadj
        by_cases hwp : w.val < p
        · have hnw_w : NW σ w = true := by simp only [NW, decide_eq_true_eq]; omega
          have := rankIn_lt_finCount (NW σ) hnw_w; omega
        · have hse_w : SE σ w = true := by simp only [SE, decide_eq_true_eq]; omega
          have := rankIn_lt_finCount (SE σ) hse_w; omega
      have hidσ := hcount_id σ (hblk_σ i)
      have hidτ' := hcount_id τ' (hblk_τ' i)
      -- Now split into the THREE Miracle Cases: `v = p`, `v = p + 1`, `p = v + 1`!
      by_cases h0 : v = p
      · -- **Miracle Case 0 (`v = p`)**: Apply IH directly + `replaceBlock_conjugate_shift0`!
        have hblk_ρ0 : IsBlock ρ p p m := by rwa [h0] at hblk_ρ'
        have hconj_AB : Conjugate A B :=
          ih m (hbM_bounds i).2 A B (restrictBlock_inClass (hblk_σ i) hσ) (restrictBlock_inClass (hblk_τ' i) hτ') hiso_i
        have hconj_ρ : Conjugate (restrictBlock ρ hblk_ρ0) B := by
          have heq : restrictBlock ρ hblk_ρ0 = A := by
            have hcast : ∀ (v1 v2 : Nat) (h : v1 = v2) (hb1 : IsBlock ρ p v1 m) (hb2 : IsBlock ρ p v2 m),
                restrictBlock ρ hb1 = restrictBlock ρ hb2 := by
              intro v1 v2 h hb1 hb2; subst h; rfl
            exact (hcast p v h0.symm hblk_ρ0 hblk_ρ').trans hA_eq'
          rw [heq]; exact hconj_AB
        have hrep_eq : replaceBlock ρ hblk_ρ B = replaceBlock ρ hblk_ρ0 B := by
          have hcast : ∀ (v1 v2 : Nat) (h : v1 = v2) (hb1 : IsBlock ρ p v1 m) (hb2 : IsBlock ρ p v2 m),
              replaceBlock ρ hb1 B = replaceBlock ρ hb2 B := by
            intro v1 v2 h hb1 hb2; subst h; rfl
          exact hcast v p h0 hblk_ρ' hblk_ρ0
        rw [hrep_eq]
        exact replaceBlock_conjugate_shift0 hblk_ρ0 hconj_ρ
      · by_cases hplus : v = p + 1
        · -- **Miracle Case `+1` (`v = p + 1`)**: Both `SE σ` and `SE τ'` are nonempty → `A, B ∈ Av(231, 4312)`!
          have hSE_ex : ∀ (P : Perm n), IsBlock P p v m → 1 ≤ finCount (SE P) →
              ∃ w : Fin n, p + m ≤ w.val ∧ (P w).val < v := by
            intro P _ hpos
            let w := nthOf (SE P) 0 (by omega)
            have hw := nthOf_mem (SE P) 0 (by omega)
            simp only [SE, decide_eq_true_eq] at hw
            exact ⟨w, hw⟩
          have hav231 : ∀ (P : Perm n) (hP : InClass P) (hblkP : IsBlock P p v m),
              1 ≤ finCount (SE P) → Avoids231 (restrictBlock P hblkP) := by
            intro P hP hblkP hpos
            rcases hSE_ex P hblkP hpos with ⟨w, hwp, hPw⟩
            rintro ⟨a, b, c, hab, hbc, hca, hab_v⟩
            have ha := restrictBlock_val hblkP a
            have hb := restrictBlock_val hblkP b
            have hc := restrictBlock_val hblkP c
            apply hP.1
            refine ⟨⟨p + a.val, by have := hblkP.1; have := a.isLt; omega⟩,
                    ⟨p + b.val, by have := hblkP.1; have := b.isLt; omega⟩,
                    ⟨p + c.val, by have := hblkP.1; have := c.isLt; omega⟩, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals (simp only [Fin.lt_def] at hab hbc hca hab_v ⊢; try have := c.isLt; omega)
          have hsp : ShiftPlusEquiv A B :=
            av231_4312_shiftPlusEquiv
              (hav231 σ hσ (hblk_σ i) (by omega)) (restrictBlock_inClass (hblk_σ i) hσ).2
              (hav231 τ' hτ' (hblk_τ' i) (by omega)) (restrictBlock_inClass (hblk_τ' i) hτ').2
              hiso_i
          have hblk_ρp : IsBlock ρ p (p + 1) m := by rwa [hplus] at hblk_ρ'
          have hsp_ρ : ShiftPlusEquiv (restrictBlock ρ hblk_ρp) B := by
            have hcast : ∀ (v1 v2 : Nat) (h : v1 = v2) (hb1 : IsBlock ρ p v1 m) (hb2 : IsBlock ρ p v2 m),
                restrictBlock ρ hb1 = restrictBlock ρ hb2 := by
              intro v1 v2 h hb1 hb2; subst h; rfl
            rw [hcast (p + 1) v hplus.symm hblk_ρp hblk_ρ', hA_eq']; exact hsp
          have hrep_eq : replaceBlock ρ hblk_ρ B = replaceBlock ρ hblk_ρp B := by
            have hcast : ∀ (v1 v2 : Nat) (h : v1 = v2) (hb1 : IsBlock ρ p v1 m) (hb2 : IsBlock ρ p v2 m),
                replaceBlock ρ hb1 B = replaceBlock ρ hb2 B := by
              intro v1 v2 h hb1 hb2; subst h; rfl
            exact hcast v (p + 1) hplus hblk_ρ' hblk_ρp
          rw [hrep_eq]
          exact replaceBlock_conjugate_shiftPlus hblk_ρp hsp_ρ
        · -- **Miracle Case `-1` (`p = v + 1`)**: Both `NW σ` and `NW τ'` are nonempty → `A, B ∈ Av(312, 3421)`!
          have hminus : p = v + 1 := by omega
          have hNW_ex : ∀ (P : Perm n), IsBlock P p v m → 1 ≤ finCount (NW P) →
              ∃ w : Fin n, w.val < p ∧ v + m ≤ (P w).val := by
            intro P _ hpos
            let w := nthOf (NW P) 0 (by omega)
            have hw := nthOf_mem (NW P) 0 (by omega)
            simp only [NW, decide_eq_true_eq] at hw
            exact ⟨w, hw⟩
          have hav312 : ∀ (P : Perm n) (hP : InClass P) (hblkP : IsBlock P p v m),
              1 ≤ finCount (NW P) → Avoids312 (restrictBlock P hblkP) := by
            intro P hP hblkP hpos
            rcases hNW_ex P hblkP hpos with ⟨w, hwp, hPw⟩
            rintro ⟨a, b, c, hab, hbc, hbc_v, hca_v⟩
            have ha := restrictBlock_val hblkP a
            have hb := restrictBlock_val hblkP b
            have hc := restrictBlock_val hblkP c
            apply hP.2
            refine ⟨w, ⟨p + a.val, by have := hblkP.1; have := a.isLt; omega⟩,
                    ⟨p + b.val, by have := hblkP.1; have := b.isLt; omega⟩,
                    ⟨p + c.val, by have := hblkP.1; have := c.isLt; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals (simp only [Fin.lt_def] at hab hbc hbc_v hca_v ⊢; try have := (restrictBlock P hblkP a).isLt; omega)
          have hsm : ShiftMinusEquiv A B :=
            av312_3421_shiftMinusEquiv
              (hav312 σ hσ (hblk_σ i) (by omega)) (restrictBlock_inClass (hblk_σ i) hσ).1
              (hav312 τ' hτ' (hblk_τ' i) (by omega)) (restrictBlock_inClass (hblk_τ' i) hτ').1
              hiso_i
          have hblk_ρm : IsBlock ρ (v + 1) v m := by rwa [hminus] at hblk_ρ'
          have hsm_ρ : ShiftMinusEquiv (restrictBlock ρ hblk_ρm) B := by
            have hcast : ∀ (p1 p2 : Nat) (h : p1 = p2) (hb1 : IsBlock ρ p1 v m) (hb2 : IsBlock ρ p2 v m),
                restrictBlock ρ hb1 = restrictBlock ρ hb2 := by
              intro p1 p2 h hb1 hb2; subst h; rfl
            rw [hcast (v + 1) p hminus.symm hblk_ρm hblk_ρ', hA_eq']; exact hsm
          have hrep_eq : replaceBlock ρ hblk_ρ B = replaceBlock ρ hblk_ρm B := by
            have hcast : ∀ (p1 p2 : Nat) (h : p1 = p2) (hb1 : IsBlock ρ p1 v m) (hb2 : IsBlock ρ p2 v m),
                replaceBlock ρ hb1 B = replaceBlock ρ hb2 B := by
              intro p1 p2 h hb1 hb2; subst h; rfl
            exact hcast p (v + 1) hminus hblk_ρ' hblk_ρm
          rw [hrep_eq]
          exact replaceBlock_conjugate_shiftMinus hblk_ρm hsm_ρ
  -- Step 6: Chain the `k` block replacements from `σ` to `τ'` by induction on `t ≤ k`!
  -- Cut point `cut t`: `0` if `t = 0`, `bP ⟨t, _⟩` if `t < k`, `n` if `t = k`!
  let cut (t : Nat) : Nat := if ht : t < k then bP ⟨t, ht⟩ else n
  have hcut_0 : cut 0 = 0 := by
    by_cases hk0 : 0 < k
    · dsimp only [cut]; simp only [hk0, ↓reduceDIte]; exact hstσ.1 hk0
    · -- `k > 0` always since `0 < n` (`2 ≤ n`) and `isModStart σ 0 = true`!
      have h0_st : isModStart σ ⟨0, by omega⟩ = true :=
        (isModStart_iff σ _).mpr (fun y _ => by simp only [Fin.le_def]; exact Nat.zero_le _)
      have hpos : rankIn (isModStart σ) ⟨0, by omega⟩ < k := rankIn_lt_finCount (isModStart σ) h0_st
      omega
  have hcut_step : ∀ (t : Nat) (ht : t < k), cut (t + 1) = bP ⟨t, ht⟩ + bM ⟨t, ht⟩ := by
    intro t ht
    by_cases ht1 : t + 1 < k
    · dsimp only [cut]; simp only [ht1, ↓reduceDIte]; exact hstσ.2.1 t ht1
    · have htk : t = k - 1 := by omega
      dsimp only [cut]; simp only [ht1, ↓reduceDIte]
      have hlast := hstσ.2.2 (by omega)
      have hmk : (⟨t, ht⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext htk
      rw [hmk]; exact hlast.symm
  have hcut_k : cut k = n := by dsimp only [cut]; simp
  -- Prove by induction on `t ≤ k`: `∃ ρ : Perm n, Conjugate σ ρ ∧ (∀ x, x.val < cut t → ρ x = τ' x) ∧ (∀ x, cut t ≤ x.val → ρ x = σ x)`!
  have hchain : ∀ (t : Nat), t ≤ k →
      ∃ ρ : Perm n, Conjugate σ ρ ∧
        (∀ x : Fin n, x.val < cut t → ρ x = τ' x) ∧
        (∀ x : Fin n, cut t ≤ x.val → ρ x = σ x) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨σ, conjugate_refl σ, fun x hx => by rw [hcut_0] at hx; omega, fun _ _ => rfl⟩
    | succ t ih_t =>
      intro htk
      have ht_lt : t < k := by omega
      rcases ih_t (by omega) with ⟨ρ, hconj_ρ, hpre, hsuf⟩
      let idx : Fin k := ⟨t, ht_lt⟩
      have hcut_t : cut t = bP idx := by dsimp only [cut, idx]; simp only [ht_lt, ↓reduceDIte]
      have hcut_t1 : cut (t + 1) = bP idx + bM idx := hcut_step t ht_lt
      -- Show `ρ` has block `idx` identical to `σ`!
      have hblk_ρ : IsBlock ρ (bP idx) (bV idx) (bM idx) := by
        refine ⟨(hblk_σ idx).1, (hblk_σ idx).2.1, fun x => ?_⟩
        by_cases hx : x.val < bP idx
        · have h1 := hpre x (by omega)
          rw [h1]
          have hout_τ : ¬ (bV idx ≤ (τ' x).val ∧ (τ' x).val < bV idx + bM idx) := fun h => by
            have := ((hblk_τ' idx).2.2 x).mpr h; omega
          exact ⟨fun h => by omega, fun h => absurd h hout_τ⟩
        · rw [hsuf x (by omega)]
          exact (hblk_σ idx).2.2 x
      have hA_eq : restrictBlock ρ hblk_ρ = restrictBlock σ (hblk_σ idx) := by
        have hfun : ∀ u : Fin (bM idx), restrictBlock ρ hblk_ρ u = restrictBlock σ (hblk_σ idx) u := fun u => by
          apply Fin.ext
          have h1 := restrictBlock_val hblk_ρ u
          have h2 := restrictBlock_val (hblk_σ idx) u
          have h3 := hsuf ⟨bP idx + u.val, by have := hblk_ρ.1; have := u.isLt; omega⟩ (by dsimp only; omega)
          rw [h3] at h1; omega
        cases h1 : restrictBlock ρ hblk_ρ with | mk f1 g1 l1 r1 =>
        cases h2 : restrictBlock σ (hblk_σ idx) with | mk f2 g2 l2 r2 =>
        have hfeq : f1 = f2 := funext fun u => by have := hfun u; rw [h1, h2] at this; exact this
        subst hfeq
        have hgeq : g1 = g2 := funext fun y => by
          have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
        subst hgeq; rfl
      let ρ' := replaceBlock ρ hblk_ρ (restrictBlock τ' (hblk_τ' idx))
      have hstep_conj : Conjugate ρ ρ' := hmiracle idx ρ hblk_ρ hA_eq
      refine ⟨ρ', conjugate_trans hconj_ρ hstep_conj, ?_, ?_⟩
      · intro x hx
        by_cases hlt : x.val < bP idx
        · have hout : ¬ (bP idx ≤ x.val ∧ x.val < bP idx + bM idx) := by omega
          rw [show ρ' x = replaceBlock ρ hblk_ρ _ x from rfl, replaceBlock_of_not_mem hblk_ρ _ hout]
          exact hpre x (by omega)
        · have hin : bP idx ≤ x.val ∧ x.val < bP idx + bM idx := by omega
          apply Fin.ext
          rw [show ρ' x = replaceBlock ρ hblk_ρ _ x from rfl, replaceBlock_of_mem hblk_ρ _ hin]
          have h := restrictBlock_val (hblk_τ' idx) ⟨x.val - bP idx, by omega⟩
          have hmk : (⟨bP idx + (x.val - bP idx), by have := (hblk_τ' idx).1; omega⟩ : Fin n) = x := by
            apply Fin.ext; dsimp only; omega
          rw [hmk] at h; exact h.symm
      · intro x hx
        have hout : ¬ (bP idx ≤ x.val ∧ x.val < bP idx + bM idx) := by omega
        rw [show ρ' x = replaceBlock ρ hblk_ρ _ x from rfl, replaceBlock_of_not_mem hblk_ρ _ hout]
        exact hsuf x (by omega)
  rcases hchain k (Nat.le_refl k) with ⟨ρ, hconj_ρ, hpre, _⟩
  have hρ_eq_τ' : ρ = τ' := by
    have hfun : ∀ x : Fin n, ρ x = τ' x := fun x => hpre x (by rw [hcut_k]; exact x.isLt)
    cases ρ with | mk f1 g1 l1 r1 =>
    cases τ' with | mk f2 g2 l2 r2 =>
    have hfeq : f1 = f2 := funext hfun
    subst hfeq
    have hgeq : g1 = g2 := funext fun y => by
      have := congrArg g1 ((r1 y).trans (r2 y).symm); rwa [l1, l1] at this
    subst hgeq; rfl
  rw [← hρ_eq_τ']
  exact hconj_ρ

end Perm

end MTV
