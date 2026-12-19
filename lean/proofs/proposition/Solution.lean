import Mathlib
import Target

private def id2 : Matrix (Fin 2) (Fin 2) ℂ :=
  fun p q => if p = q then 1 else 0

private def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i p q =>
    if i = 0 then
      if p = q then 0 else 1
    else if i = 1 then
      if p = q then 0 else if p = 0 then -Complex.I else Complex.I
    else
      if p = q then (if p = 0 then 1 else -1) else 0

private def kron4 (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  fun u v => Finset.univ.prod fun q : Fin 4 => f q (u q) (v q)

private lemma id2_eq_one : id2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext p q
  simp [id2, Matrix.one_apply]

private lemma id2_herm (p q : Fin 2) : id2 p q = star (id2 q p) := by
  fin_cases p <;> fin_cases q <;> simp [id2]

private lemma pauli_herm (i : Fin 3) (p q : Fin 2) : pauli i p q = star (pauli i q p) := by
  fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [pauli]

private lemma pauli_mul_self (i : Fin 3) : pauli i * pauli i = id2 := by
  fin_cases i <;> ext p q <;> fin_cases p <;> fin_cases q <;>
    simp [pauli, id2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_anticomm (i j : Fin 3) (hij : i ≠ j) :
    pauli i * pauli j + pauli j * pauli i = 0 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma kron4_one : kron4 (fun _ => id2) = (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) := by
  ext u v
  by_cases h : u = v
  · subst h
    simp [kron4, id2]
  · simp only [kron4, Matrix.one_apply, h, ite_false]
    obtain ⟨q, hq⟩ : ∃ q : Fin 4, u q ≠ v q := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [id2, hq])

private lemma kron4_herm (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ q p r, f q p r = star (f q r p)) (u v : Fin 4 → Fin 2) :
    kron4 f u v = star (kron4 f v u) := by
  simp only [kron4, star_prod]
  refine Finset.prod_congr rfl ?_
  intro q _
  exact hf q (u q) (v q)

private lemma kron4_mul (f g : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 f * kron4 g = kron4 (fun q => f q * g q) := by
  ext u v
  simp only [Matrix.mul_apply, kron4]
  have h1 : ∀ w : Fin 4 → Fin 2,
      (Finset.univ.prod fun q : Fin 4 => f q (u q) (w q)) *
      (Finset.univ.prod fun q : Fin 4 => g q (w q) (v q)) =
      Finset.univ.prod fun q : Fin 4 => f q (u q) (w q) * g q (w q) (v q) := fun w =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun q x => f q (u q) x * g q x (v q))).symm

private lemma kron4_zero_at (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (q0 : Fin 4) (hq0 : f q0 = 0) :
    kron4 f = 0 := by
  ext u v
  simp only [kron4, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ q0) (by simp [hq0])

private lemma kron4_add_at (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (q0 : Fin 4)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (fun q => if q = q0 then A + B else f q) =
      kron4 (fun q => if q = q0 then A else f q) +
      kron4 (fun q => if q = q0 then B else f q) := by
  ext u v
  simp only [kron4, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0)]
  have hrest :
      (Finset.univ.erase q0).prod (fun q => (if q = q0 then A + B else f q) (u q) (v q)) =
      (Finset.univ.erase q0).prod (fun q => f q (u q) (v q)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [Finset.ne_of_mem_erase hq]
  have hrestA :
      (Finset.univ.erase q0).prod (fun q => (if q = q0 then A else f q) (u q) (v q)) =
      (Finset.univ.erase q0).prod (fun q => f q (u q) (v q)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [Finset.ne_of_mem_erase hq]
  have hrestB :
      (Finset.univ.erase q0).prod (fun q => (if q = q0 then B else f q) (u q) (v q)) =
      (Finset.univ.erase q0).prod (fun q => f q (u q) (v q)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [Finset.ne_of_mem_erase hq]
  rw [hrest, hrestA, hrestB]
  simp only [ite_true, Matrix.add_apply]
  ring

private lemma kron4_smul_zero (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (fun q => if q = 0 then c • A else f q) =
      c • kron4 (fun q => if q = 0 then A else f q) := by
  ext u v
  simp only [kron4, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
  have hrest :
      (Finset.univ.erase (0 : Fin 4)).prod (fun q => (if q = 0 then c • A else f q) (u q) (v q)) =
      (Finset.univ.erase (0 : Fin 4)).prod (fun q => (if q = 0 then A else f q) (u q) (v q)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [Finset.ne_of_mem_erase hq]
  rw [hrest]
  simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma trace_mul_herm_im (ρ G : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hρ : ∀ u v, ρ u v = star (ρ v u)) (hG : ∀ u v, G u v = star (G v u)) :
    (Matrix.trace (ρ * G)).im = 0 := by
  have hstar : star (Matrix.trace (ρ * G)) = Matrix.trace (ρ * G) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← hρ u v, ← hG v u, mul_comm]
  have him : -(Matrix.trace (ρ * G)).im = (Matrix.trace (ρ * G)).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
  linarith

private lemma trace_mul_herm_eq_re (ρ G : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hρ : ∀ u v, ρ u v = star (ρ v u)) (hG : ∀ u v, G u v = star (G v u)) :
    Matrix.trace (ρ * G) = ((Matrix.trace (ρ * G)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_mul_herm_im ρ G hρ hG]

private lemma sum_sq_le_one_of_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hρ_psd : ∀ z : (Fin 4 → Fin 2) → ℂ,
      0 ≤ (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * ρ u v * z v).re)
    (hρ_tr : Matrix.trace ρ = 1)
    (G : ι → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hG_herm : ∀ k u v, G k u v = star (G k v u))
    (hG_sq : ∀ k, G k * G k = 1)
    (hG_anti : ∀ k l, k ≠ l → G k * G l + G l * G k = 0) :
    (Finset.univ.sum fun k : ι => ((Matrix.trace (ρ * G k)).re) ^ 2) ≤ 1 := by
  let c : ι → ℝ := fun k => (Matrix.trace (ρ * G k)).re
  let S : ℝ := Finset.univ.sum fun k : ι => c k ^ 2
  let H : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
    Finset.univ.sum fun k : ι => (c k : ℂ) • G k
  have hH_herm : ∀ u v, H u v = star (H v u) := by
    intro u v
    simp only [H, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG_herm k u v, Complex.star_def, Complex.conj_ofReal, mul_comm]
  let B : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := H - 1
  have hB_herm : ∀ u v, B u v = star (B v u) := by
    intro u v
    simp only [B, Matrix.sub_apply, star_sub, hH_herm u v]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  have hH_sq : H * H = (S : ℂ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) := by
    have h2 : (2 : ℂ) • (H * H) = (2 : ℂ) • ((S : ℂ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)) := by
      have hmul : H * H = Finset.univ.sum fun k : ι => Finset.univ.sum fun l : ι =>
          ((c k : ℂ) * (c l : ℂ)) • (G k * G l) := by
        dsimp only [H]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      have hmul' : H * H = Finset.univ.sum fun k : ι => Finset.univ.sum fun l : ι =>
          ((c k : ℂ) * (c l : ℂ)) • (G l * G k) := by
        rw [hmul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        ring
      calc
        (2 : ℂ) • (H * H) = H * H + H * H := by
            ext u v; simp [two_mul]
        _ = (Finset.univ.sum fun k : ι => Finset.univ.sum fun l : ι =>
              ((c k : ℂ) * (c l : ℂ)) • (G k * G l)) +
            (Finset.univ.sum fun k : ι => Finset.univ.sum fun l : ι =>
              ((c k : ℂ) * (c l : ℂ)) • (G l * G k)) := congr_arg₂ (· + ·) hmul hmul'
        _ = Finset.univ.sum fun k : ι => Finset.univ.sum fun l : ι =>
              ((c k : ℂ) * (c l : ℂ)) • (G k * G l + G l * G k) := by
            simp only [← Finset.sum_add_distrib, ← smul_add]
        _ = Finset.univ.sum fun k : ι => ((c k : ℂ) * (c k : ℂ)) • (G k * G k + G k * G k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · intro l _ hlk
              rw [hG_anti k l hlk.symm, smul_zero]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = Finset.univ.sum fun k : ι => ((2 : ℂ) * ((c k ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hG_sq k]
            ext u v; simp; ring
        _ = (2 : ℂ) • ((S : ℂ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)) := by
            rw [← Finset.sum_smul]
            simp only [S, Complex.ofReal_sum, ← Finset.mul_sum, smul_smul]
    exact smul_right_injective (Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2
  have hnonneg : 0 ≤ (Matrix.trace (ρ * (B * B))).re := by
    have hcyc : Matrix.trace (ρ * (B * B)) = Matrix.trace (B * ρ * B) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hcyc]
    have hre : (Matrix.trace (B * ρ * B)).re =
        Finset.univ.sum fun w : Fin 4 → Fin 2 =>
          (Finset.univ.sum fun u : Fin 4 → Fin 2 =>
            Finset.univ.sum fun v : Fin 4 → Fin 2 => star (B u w) * ρ u v * B v w).re := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => congrArg Complex.re ?_
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [← hB_herm w u]
    rw [hre]
    exact Finset.sum_nonneg fun w _ => hρ_psd (fun u => B u w)
  have htrH : (Matrix.trace (ρ * H)).re = S := by
    have h1 : Matrix.trace (ρ * H) = Finset.univ.sum fun k : ι => (c k : ℂ) * Matrix.trace (ρ * G k) := by
      simp only [H, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c, sq]
  have hBsq : B * B = H * H - (2 : ℂ) • H + 1 := by
    ext u v
    simp only [B, sub_mul, mul_sub, one_mul, mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hexp : (Matrix.trace (ρ * (B * B))).re = 1 - S := by
    rw [hBsq, mul_add, mul_sub, Matrix.mul_smul, mul_one, hH_sq, Matrix.mul_smul, mul_one,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hρ_tr]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re,
      Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    linarith [htrH]
  linarith

private lemma pair_corr_sum_le_three
    (ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hρ_psd : ∀ z : (Fin 4 → Fin 2) → ℂ,
      0 ≤ (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * ρ u v * z v).re)
    (hρ_tr : Matrix.trace ρ = 1) :
    (Finset.univ.sum fun x : Fin 3 =>
      Finset.univ.sum fun i : Fin 3 =>
        Finset.univ.sum fun j : Fin 3 =>
          ((Matrix.trace (ρ * kron4 (fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2))).re) ^ 2) ≤ 3 := by
  have hshift : ∀ s : Fin 3,
      (Finset.univ.sum fun p : Fin 3 × Fin 3 =>
        ((Matrix.trace (ρ * kron4 (fun q => if q = 0 then pauli (p.1 + s) else if q = p.1.succ then pauli p.2 else id2))).re) ^ 2) ≤ 1 := by
    intro s
    let G : Fin 3 × Fin 3 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
      fun p => kron4 (fun q => if q = 0 then pauli (p.1 + s) else if q = p.1.succ then pauli p.2 else id2)
    refine sum_sq_le_one_of_anticomm ρ hρ_psd hρ_tr G ?_ ?_ ?_
    · intro p u v
      refine kron4_herm _ (fun q a b => ?_) u v
      split_ifs
      · exact pauli_herm _ a b
      · exact pauli_herm _ a b
      · exact id2_herm a b
    · intro p
      simp only [G, kron4_mul]
      have hfn : (fun q : Fin 4 =>
          (if q = 0 then pauli (p.1 + s) else if q = p.1.succ then pauli p.2 else id2) *
          (if q = 0 then pauli (p.1 + s) else if q = p.1.succ then pauli p.2 else id2)) =
          fun _ => id2 := by
        ext q a b
        by_cases h0 : q = 0
        · simp [h0, pauli_mul_self]
        · by_cases h1 : q = p.1.succ
          · simp [h1, pauli_mul_self]
          · simp [h0, h1, id2_eq_one]
      rw [hfn, kron4_one]
    · intro p r hpr
      simp only [G, kron4_mul]
      rcases p with ⟨px, pj⟩
      rcases r with ⟨rx, rj⟩
      by_cases hx : px = rx
      · subst hx
        have hj : pj ≠ rj := fun h2 => hpr (by rw [h2])
        have hL : kron4 (fun q =>
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli pj else id2) *
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli rj else id2)) =
            kron4 (fun q => if q = px.succ then pauli pj * pauli rj else id2) := by
          congr 1
          ext q a b
          by_cases h0 : q = 0
          · have hne : (0 : Fin 4) ≠ px.succ := (Fin.succ_ne_zero px).symm
            simp [h0, hne, pauli_mul_self]
          · by_cases h1 : q = px.succ
            · simp [h1]
            · simp [h0, h1, id2_eq_one]
        have hR : kron4 (fun q =>
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli rj else id2) *
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli pj else id2)) =
            kron4 (fun q => if q = px.succ then pauli rj * pauli pj else id2) := by
          congr 1
          ext q a b
          by_cases h0 : q = 0
          · have hne : (0 : Fin 4) ≠ px.succ := (Fin.succ_ne_zero px).symm
            simp [h0, hne, pauli_mul_self]
          · by_cases h1 : q = px.succ
            · simp [h1]
            · simp [h0, h1, id2_eq_one]
        rw [hL, hR, ← kron4_add_at (fun _ => id2) px.succ _ _, pauli_anticomm pj rj hj]
        exact kron4_zero_at _ px.succ (by simp)
      · have his : px + s ≠ rx + s := fun h => hx (add_right_cancel h)
        let frest : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
          fun q => if q = px.succ then pauli pj else if q = rx.succ then pauli rj else id2
        have hL : kron4 (fun q =>
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli pj else id2) *
            (if q = 0 then pauli (rx + s) else if q = rx.succ then pauli rj else id2)) =
            kron4 (fun q => if q = 0 then pauli (px + s) * pauli (rx + s) else frest q) := by
          congr 1
          ext q a b
          by_cases h0 : q = 0
          · simp [h0]
          · by_cases h1 : q = px.succ
            · simp [frest, h1, hx, id2_eq_one]
            · by_cases h2 : q = rx.succ
              · simp [frest, h2, Ne.symm hx, id2_eq_one]
              · simp [frest, h0, h1, h2, id2_eq_one]
        have hR : kron4 (fun q =>
            (if q = 0 then pauli (rx + s) else if q = rx.succ then pauli rj else id2) *
            (if q = 0 then pauli (px + s) else if q = px.succ then pauli pj else id2)) =
            kron4 (fun q => if q = 0 then pauli (rx + s) * pauli (px + s) else frest q) := by
          congr 1
          ext q a b
          by_cases h0 : q = 0
          · simp [h0]
          · by_cases h1 : q = px.succ
            · simp [frest, h1, hx, id2_eq_one]
            · by_cases h2 : q = rx.succ
              · simp [frest, h2, Ne.symm hx, id2_eq_one]
              · simp [frest, h0, h1, h2, id2_eq_one]
        rw [hL, hR, ← kron4_add_at frest 0 _ _, pauli_anticomm _ _ his]
        exact kron4_zero_at _ 0 (by simp)
  have h0 := hshift 0
  have h1 := hshift 1
  have h2 := hshift 2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue,
    add_zero, Fin.reduceAdd] at h0 h1 h2 ⊢
  linarith

private lemma abs_det_rpow_le_frob_div_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.rpow |M.det| ((2 : ℝ) / 3) ≤
      (Finset.univ.sum fun i : Fin 3 => Finset.univ.sum fun j : Fin 3 => M i j ^ 2) / 3 := by
  let r : Fin 3 → ℝ := fun i => M i 0 ^ 2 + M i 1 ^ 2 + M i 2 ^ 2
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => by
    simp only [r]
    positivity
  have hF_eq : (Finset.univ.sum fun i : Fin 3 => Finset.univ.sum fun j : Fin 3 => M i j ^ 2) =
      r 0 + r 1 + r 2 := by
    simp [Fin.sum_univ_three, r]
  let c0 : ℝ := M 1 1 * M 2 2 - M 1 2 * M 2 1
  let c1 : ℝ := M 1 2 * M 2 0 - M 1 0 * M 2 2
  let c2 : ℝ := M 1 0 * M 2 1 - M 1 1 * M 2 0
  have hdet : M.det = M 0 0 * c0 + M 0 1 * c1 + M 0 2 * c2 := by
    rw [Matrix.det_fin_three]
    simp only [c0, c1, c2]
    ring
  have hcs1 : M.det ^ 2 ≤ r 0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by
    rw [hdet]
    have hdiff : r 0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) - (M 0 0 * c0 + M 0 1 * c1 + M 0 2 * c2) ^ 2 =
        (M 0 0 * c1 - M 0 1 * c0) ^ 2 + (M 0 1 * c2 - M 0 2 * c1) ^ 2 + (M 0 2 * c0 - M 0 0 * c2) ^ 2 := by
      simp only [r]; ring
    nlinarith [sq_nonneg (M 0 0 * c1 - M 0 1 * c0), sq_nonneg (M 0 1 * c2 - M 0 2 * c1),
      sq_nonneg (M 0 2 * c0 - M 0 0 * c2)]
  have hcs2 : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ r 1 * r 2 := by
    have hdiff : r 1 * r 2 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) =
        (M 1 0 * M 2 0 + M 1 1 * M 2 1 + M 1 2 * M 2 2) ^ 2 := by
      simp only [r, c0, c1, c2]; ring
    nlinarith [sq_nonneg (M 1 0 * M 2 0 + M 1 1 * M 2 1 + M 1 2 * M 2 2)]
  have hhad : M.det ^ 2 ≤ r 0 * r 1 * r 2 := by
    calc
      M.det ^ 2 ≤ r 0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := hcs1
      _ ≤ r 0 * (r 1 * r 2) := mul_le_mul_of_nonneg_left hcs2 (hr_nonneg 0)
      _ = r 0 * r 1 * r 2 := by ring
  have hamgm : 27 * (r 0 * r 1 * r 2) ≤ (r 0 + r 1 + r 2) ^ 3 := by
    have hid : (r 0 + r 1 + r 2) ^ 3 - 27 * (r 0 * r 1 * r 2) =
        ((r 0 + r 1 + r 2) * ((r 0 - r 1) ^ 2 + (r 1 - r 2) ^ 2 + (r 2 - r 0) ^ 2)) / 2 +
        3 * (r 0 * (r 1 - r 2) ^ 2 + r 1 * (r 2 - r 0) ^ 2 + r 2 * (r 0 - r 1) ^ 2) := by
      ring
    have h1 : 0 ≤ (r 0 + r 1 + r 2) * ((r 0 - r 1) ^ 2 + (r 1 - r 2) ^ 2 + (r 2 - r 0) ^ 2) :=
      mul_nonneg (by linarith [hr_nonneg 0, hr_nonneg 1, hr_nonneg 2]) (by positivity)
    have h2 : 0 ≤ r 0 * (r 1 - r 2) ^ 2 + r 1 * (r 2 - r 0) ^ 2 + r 2 * (r 0 - r 1) ^ 2 := by
      have a0 := mul_nonneg (hr_nonneg 0) (sq_nonneg (r 1 - r 2))
      have a1 := mul_nonneg (hr_nonneg 1) (sq_nonneg (r 2 - r 0))
      have a2 := mul_nonneg (hr_nonneg 2) (sq_nonneg (r 0 - r 1))
      linarith
    linarith
  have hsq : |M.det| ^ 2 ≤ ((r 0 + r 1 + r 2) / 3) ^ 3 := by
    rw [sq_abs]
    linarith
  rw [hF_eq]
  have hF3 : 0 ≤ (r 0 + r 1 + r 2) / 3 := by linarith [hr_nonneg 0, hr_nonneg 1, hr_nonneg 2]
  have hrpow : (|M.det| ^ 2) ^ ((1 : ℝ) / 3) ≤ (((r 0 + r 1 + r 2) / 3) ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (sq_nonneg |M.det|) hsq (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hL : (|M.det| ^ 2) ^ ((1 : ℝ) / 3) = |M.det| ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast |M.det| 2, ← Real.rpow_mul (abs_nonneg M.det)]
    norm_num
  have hR : (((r 0 + r 1 + r 2) / 3) ^ 3) ^ ((1 : ℝ) / 3) = (r 0 + r 1 + r 2) / 3 := by
    rw [← Real.rpow_natCast ((r 0 + r 1 + r 2) / 3) 3, ← Real.rpow_mul hF3]
    norm_num
  change |M.det| ^ ((2 : ℝ) / 3) ≤ (r 0 + r 1 + r 2) / 3
  linarith



private lemma filter_entry_eq (a T : Fin 3 → ℝ) (b s : ℝ) (hs : s ≠ 0) (h1s : 1 + s ≠ 0)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 - s ^ 2) (i : Fin 3) :
    (-a i / s ^ 2) * b + (1 / s) * T i +
      (a i / ((1 + s) * s ^ 2)) * (Finset.univ.sum fun k : Fin 3 => a k * T k) =
    Finset.univ.sum fun k : Fin 3 =>
      ((if i = k then 1 / s else 0) + a i * a k / ((1 + s) * s ^ 2)) * (T k - a k * b) := by
  simp only [Fin.sum_univ_three]
  fin_cases i
  · simp; field_simp [hs, h1s]; linear_combination (a 0 * b) * ha
  · simp; field_simp [hs, h1s]; linear_combination (a 1 * b) * ha
  · simp; field_simp [hs, h1s]; linear_combination (a 2 * b) * ha

private lemma filter_L_det (a : Fin 3 → ℝ) (s : ℝ) (hs : s ≠ 0) (h1s : 1 + s ≠ 0)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 - s ^ 2) :
    Matrix.det ((fun i k : Fin 3 => (if i = k then 1 / s else 0) + a i * a k / ((1 + s) * s ^ 2)) : Matrix (Fin 3) (Fin 3) ℝ) =
      1 / (s ^ 2) ^ 2 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i k => (if i = k then 1 / s else 0) + a i * a k / ((1 + s) * s ^ 2)
  change L.det = 1 / (s ^ 2) ^ 2
  rw [Matrix.det_fin_three]
  simp [L]
  field_simp [hs, h1s]
  linear_combination (1 + s) ^ 2 * s ^ 2 * ha

private lemma filter_pauli_alg (a : Fin 3 → ℝ) (aNormSq : ℝ)
    (haNormSq : aNormSq = Finset.univ.sum fun i : Fin 3 => a i ^ 2)
    (hs_sq_pos : 0 < 1 - aNormSq) :
    let s : ℝ := Real.sqrt (1 - aNormSq)
    let c : ℝ := Real.sqrt (2 * (1 + s))
    let α : ℝ := (1 + s) / (c * s)
    let β : ℝ := -1 / (c * s)
    let A : Matrix (Fin 2) (Fin 2) ℂ := Finset.univ.sum fun k : Fin 3 => ((a k : ℝ) : ℂ) • pauli k
    let M : Matrix (Fin 2) (Fin 2) ℂ := (α : ℂ) • id2 + (β : ℂ) • A
    (∀ p q, M p q = star (M q p)) ∧
    (M * M = ((1 / s ^ 2 : ℝ) : ℂ) • id2 + ((-1 / s ^ 2 : ℝ) : ℂ) • A) ∧
    (∀ i : Fin 3, M * pauli i * M =
      ((-a i / s ^ 2 : ℝ) : ℂ) • id2 + ((1 / s : ℝ) : ℂ) • pauli i +
        ((a i / ((1 + s) * s ^ 2) : ℝ) : ℂ) • A) := by
  intro s c α β A M
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
  have hs_sq : s ^ 2 = 1 - aNormSq := Real.sq_sqrt (le_of_lt hs_sq_pos)
  have h1s_pos : 0 < 1 + s := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 2 * (1 + s) := Real.sq_sqrt (by linarith)
  have hcs_ne : c * s ≠ 0 := mul_ne_zero (ne_of_gt hc_pos) (ne_of_gt hs_pos)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
  have h_ab : 2 * α * β = -1 / s ^ 2 := by
    simp only [α, β]
    field_simp [hcs_ne, hs_ne]
    nlinarith [hc_sq]
  have h_apb : α ^ 2 + β ^ 2 * aNormSq = 1 / s ^ 2 := by
    simp only [α, β]
    field_simp [hcs_ne, hs_ne]
    nlinarith [hc_sq, hs_sq]
  have h_amb : α ^ 2 - β ^ 2 * aNormSq = 1 / s := by
    simp only [α, β]
    field_simp [hcs_ne, hs_ne]
    nlinarith [hc_sq, hs_sq]
  have h_2b2 : 2 * β ^ 2 = 1 / ((1 + s) * s ^ 2) := by
    simp only [β]
    field_simp [hcs_ne, hs_ne, h1s_ne]
    nlinarith [hc_sq]
  have hA_herm : ∀ p q, A p q = star (A q p) := by
    intro p q
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pauli_herm k p q, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hM_herm : ∀ p q, M p q = star (M q p) := by
    intro p q
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul']
    rw [id2_herm p q, hA_herm p q]
    simp
  have hA_sq : A * A = ((aNormSq : ℝ) : ℂ) • id2 := by
    have h2 : (2 : ℂ) • (A * A) = (2 : ℂ) • (((aNormSq : ℝ) : ℂ) • id2) := by
      have hmul : A * A = Finset.univ.sum fun k : Fin 3 => Finset.univ.sum fun l : Fin 3 =>
          ((a k : ℂ) * (a l : ℂ)) • (pauli k * pauli l) := by
        dsimp only [A]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      have hmul' : A * A = Finset.univ.sum fun k : Fin 3 => Finset.univ.sum fun l : Fin 3 =>
          ((a k : ℂ) * (a l : ℂ)) • (pauli l * pauli k) := by
        rw [hmul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        ring
      calc
        (2 : ℂ) • (A * A) = A * A + A * A := by ext p q; simp [two_mul]
        _ = (Finset.univ.sum fun k : Fin 3 => Finset.univ.sum fun l : Fin 3 =>
              ((a k : ℂ) * (a l : ℂ)) • (pauli k * pauli l)) +
            (Finset.univ.sum fun k : Fin 3 => Finset.univ.sum fun l : Fin 3 =>
              ((a k : ℂ) * (a l : ℂ)) • (pauli l * pauli k)) := congr_arg₂ (· + ·) hmul hmul'
        _ = Finset.univ.sum fun k : Fin 3 => Finset.univ.sum fun l : Fin 3 =>
              ((a k : ℂ) * (a l : ℂ)) • (pauli k * pauli l + pauli l * pauli k) := by
            simp only [← Finset.sum_add_distrib, ← smul_add]
        _ = Finset.univ.sum fun k : Fin 3 =>
              ((a k : ℂ) * (a k : ℂ)) • (pauli k * pauli k + pauli k * pauli k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · intro l _ hlk; rw [pauli_anticomm k l hlk.symm, smul_zero]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = Finset.univ.sum fun k : Fin 3 => ((2 : ℂ) * ((a k ^ 2 : ℝ) : ℂ)) • id2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pauli_mul_self k]
            ext p q; simp; ring
        _ = (2 : ℂ) • (((aNormSq : ℝ) : ℂ) • id2) := by
            rw [← Finset.sum_smul]
            simp only [haNormSq, Complex.ofReal_sum, ← Finset.mul_sum, smul_smul]
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2
  have hA_anti : ∀ i : Fin 3, A * pauli i + pauli i * A = ((2 * a i : ℝ) : ℂ) • id2 := by
    intro i
    simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      ← Finset.sum_add_distrib, ← smul_add]
    rw [Finset.sum_eq_single i]
    · rw [pauli_mul_self i]
      ext p q; simp; ring
    · intro k _ hki
      rw [pauli_anticomm k i hki, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hA_pauli_A : ∀ i : Fin 3,
      A * pauli i * A = ((2 * a i : ℝ) : ℂ) • A - ((aNormSq : ℝ) : ℂ) • pauli i := by
    intro i
    have h1 : A * pauli i = ((2 * a i : ℝ) : ℂ) • id2 - pauli i * A :=
      eq_sub_of_add_eq (hA_anti i)
    rw [h1, sub_mul, Matrix.smul_mul, id2_eq_one, one_mul, Matrix.mul_assoc, hA_sq,
      Matrix.mul_smul, id2_eq_one, mul_one]
  have hM_sq : M * M = ((1 / s ^ 2 : ℝ) : ℂ) • id2 + ((-1 / s ^ 2 : ℝ) : ℂ) • A := by
    have hid : id2 * A = A := by rw [id2_eq_one, one_mul]
    have hid' : A * id2 = A := by rw [id2_eq_one, mul_one]
    have hid2 : id2 * id2 = id2 := by rw [id2_eq_one, one_mul]
    have hexp : M * M = (((α ^ 2 + β ^ 2 * aNormSq : ℝ) : ℂ)) • id2 + (((2 * α * β : ℝ) : ℂ)) • A := by
      simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hid2, hid, hid', hA_sq]
      ext p q; simp; ring
    rw [hexp, h_apb, h_ab]
  have hM_pauli_M : ∀ i : Fin 3,
      M * pauli i * M =
        ((-a i / s ^ 2 : ℝ) : ℂ) • id2 + ((1 / s : ℝ) : ℂ) • pauli i +
          ((a i / ((1 + s) * s ^ 2) : ℝ) : ℂ) • A := by
    intro i
    have hidL : id2 * pauli i = pauli i := by rw [id2_eq_one, one_mul]
    have hidR : pauli i * id2 = pauli i := by rw [id2_eq_one, mul_one]
    have hidM : id2 * pauli i * id2 = pauli i := by rw [hidL, hidR]
    have hidA : id2 * pauli i * A = pauli i * A := by rw [hidL]
    have hAid : A * pauli i * id2 = A * pauli i := by rw [Matrix.mul_assoc, hidR]
    have hexp : M * pauli i * M =
        (((2 * α * β * a i : ℝ) : ℂ)) • id2 +
        (((α ^ 2 - β ^ 2 * aNormSq : ℝ) : ℂ)) • pauli i +
        (((2 * β ^ 2 * a i : ℝ) : ℂ)) • A := by
      have hstep1 : M * pauli i * M =
          ((α : ℂ) * (α : ℂ)) • pauli i +
          ((α : ℂ) * (β : ℂ)) • (A * pauli i + pauli i * A) +
          ((β : ℂ) * (β : ℂ)) • (A * pauli i * A) := by
        simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hidM, hidA, hAid]
        ext p q; simp; ring
      rw [hstep1, hA_anti i, hA_pauli_A i]
      ext p q; simp; ring
    have h1 : 2 * α * β * a i = -a i / s ^ 2 := by rw [h_ab]; ring
    have h2 : 2 * β ^ 2 * a i = a i / ((1 + s) * s ^ 2) := by rw [h_2b2]; ring
    rw [hexp, h1, h_amb, h2]
  exact ⟨hM_herm, hM_sq, hM_pauli_M⟩

private lemma conj_psd
    (ρ Mfull : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (hρ_psd : ∀ z : (Fin 4 → Fin 2) → ℂ,
      0 ≤ (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * ρ u v * z v).re)
    (hMfull_herm : ∀ u v, Mfull u v = star (Mfull v u)) :
    ∀ z : (Fin 4 → Fin 2) → ℂ,
      0 ≤ (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * (Mfull * ρ * Mfull) u v * z v).re := by
  intro z
  let w : (Fin 4 → Fin 2) → ℂ := fun u' => Finset.univ.sum fun u => Mfull u' u * z u
  have hrew : (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * (Mfull * ρ * Mfull) u v * z v) =
      Finset.univ.sum fun u' => Finset.univ.sum fun v' => star (w u') * ρ u' v' * w v' := by
    have hL : (Finset.univ.sum fun u => Finset.univ.sum fun v => star (z u) * (Mfull * ρ * Mfull) u v * z v) =
        Finset.univ.sum fun u => Finset.univ.sum fun v =>
          Finset.univ.sum fun u' => Finset.univ.sum fun v' =>
            (star (z u) * star (Mfull u' u)) * ρ u' v' * (Mfull v' v * z v) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
      rw [← hMfull_herm u u']; ring
    have hR : (Finset.univ.sum fun u' => Finset.univ.sum fun v' => star (w u') * ρ u' v' * w v') =
        Finset.univ.sum fun u' => Finset.univ.sum fun v' =>
          Finset.univ.sum fun u => Finset.univ.sum fun v =>
            (star (z u) * star (Mfull u' u)) * ρ u' v' * (Mfull v' v * z v) := by
      refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
      simp only [w, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hL, hR]
    let f : (Fin 4 → Fin 2) → (Fin 4 → Fin 2) → (Fin 4 → Fin 2) → (Fin 4 → Fin 2) → ℂ :=
      fun u v u' v' => (star (z u) * star (Mfull u' u)) * ρ u' v' * (Mfull v' v * z v)
    change (Finset.univ.sum fun u => Finset.univ.sum fun v =>
        Finset.univ.sum fun u' => Finset.univ.sum fun v' => f u v u' v') =
      (Finset.univ.sum fun u' => Finset.univ.sum fun v' =>
        Finset.univ.sum fun u => Finset.univ.sum fun v => f u v u' v')
    calc
      (Finset.univ.sum fun u => Finset.univ.sum fun v =>
          Finset.univ.sum fun u' => Finset.univ.sum fun v' => f u v u' v')
          = Finset.univ.sum fun u => Finset.univ.sum fun u' =>
              Finset.univ.sum fun v => Finset.univ.sum fun v' => f u v u' v' :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = Finset.univ.sum fun u' => Finset.univ.sum fun u =>
            Finset.univ.sum fun v => Finset.univ.sum fun v' => f u v u' v' :=
            Finset.sum_comm
      _ = Finset.univ.sum fun u' => Finset.univ.sum fun u =>
            Finset.univ.sum fun v' => Finset.univ.sum fun v => f u v u' v' :=
            Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = Finset.univ.sum fun u' => Finset.univ.sum fun v' =>
            Finset.univ.sum fun u => Finset.univ.sum fun v => f u v u' v' :=
            Finset.sum_congr rfl fun u' _ => Finset.sum_comm
  rw [hrew]
  exact hρ_psd w

theorem wishpool_solution : wishpool_target_prop := by
  intro ρ hρ_herm hρ_psd hρ_tr
  dsimp only
  let expect : (Fin 4 → Fin 2 → Fin 2 → ℂ) → ℝ := fun observable =>
    (Finset.univ.sum fun u : Fin 4 → Fin 2 =>
      Finset.univ.sum fun v : Fin 4 → Fin 2 =>
        ρ u v * (Finset.univ.prod fun q : Fin 4 => observable q (v q) (u q))).re
  have hexpect_eq : ∀ f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      expect f = (Matrix.trace (ρ * kron4 f)).re := by
    intro f
    simp [expect, Matrix.trace, Matrix.diag, Matrix.mul_apply, kron4]
  let a : Fin 3 → ℝ := fun i =>
    expect fun q => if q = 0 then pauli i else id2
  let aNormSq : ℝ := Finset.univ.sum fun i : Fin 3 => a i ^ 2
  have ha_le : aNormSq ≤ 1 := by
    have h := sum_sq_le_one_of_anticomm ρ hρ_psd hρ_tr
      (fun i : Fin 3 => kron4 (fun q => if q = 0 then pauli i else id2))
      (fun i u v => kron4_herm _ (fun q p r => by
        split_ifs
        · exact pauli_herm i p r
        · exact id2_herm p r) u v)
      (fun i => by
        rw [kron4_mul]
        have hfn : (fun q : Fin 4 =>
            (if q = 0 then pauli i else id2) * (if q = 0 then pauli i else id2)) =
            fun _ => id2 := by
          ext q p r
          by_cases h0 : q = 0
          · simp [h0, pauli_mul_self]
          · simp [h0, id2_eq_one]
        rw [hfn, kron4_one])
      (fun i j hij => by
        rw [kron4_mul, kron4_mul]
        have hL : kron4 (fun q => (if q = 0 then pauli i else id2) * (if q = 0 then pauli j else id2)) =
            kron4 (fun q => if q = 0 then pauli i * pauli j else id2) := by
          congr 1; ext q p r; by_cases h0 : q = 0 <;> simp [h0, id2_eq_one]
        have hR : kron4 (fun q => (if q = 0 then pauli j else id2) * (if q = 0 then pauli i else id2)) =
            kron4 (fun q => if q = 0 then pauli j * pauli i else id2) := by
          congr 1; ext q p r; by_cases h0 : q = 0 <;> simp [h0, id2_eq_one]
        rw [hL, hR, ← kron4_add_at (fun _ => id2) 0 _ _, pauli_anticomm i j hij]
        exact kron4_zero_at _ 0 (by simp))
    have heq : aNormSq = Finset.univ.sum fun k : Fin 3 =>
        ((Matrix.trace (ρ * kron4 (fun q => if q = 0 then pauli k else id2))).re) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hexpect_eq]
      rfl
    rw [heq]
    exact h
  by_cases ha1 : aNormSq = 1
  · have hzero : (Finset.univ.sum fun x : Fin 3 =>
        Real.rpow (@ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1)) 0
          (abs (Matrix.det (fun i j : Fin 3 =>
            (expect fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2) -
              a i * (expect fun q => if q = x.succ then pauli j else id2))) / (1 - aNormSq) ^ 2))
          ((2 : ℝ) / 3)) = 0 := by
      simp [ha1, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
    change (Finset.univ.sum fun x : Fin 3 =>
        Real.rpow (@ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1)) 0
          (abs (Matrix.det (fun i j : Fin 3 =>
            (expect fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2) -
              a i * (expect fun q => if q = x.succ then pauli j else id2))) / (1 - aNormSq) ^ 2))
          ((2 : ℝ) / 3)) ≤ 1
    linarith
  · have hs_sq_pos : 0 < 1 - aNormSq := lt_of_le_of_ne (by linarith) (fun h => ha1 (by linarith))
    let s : ℝ := Real.sqrt (1 - aNormSq)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
    have hs_sq : s ^ 2 = 1 - aNormSq := Real.sq_sqrt (le_of_lt hs_sq_pos)
    have h1s_pos : 0 < 1 + s := by linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
    let c : ℝ := Real.sqrt (2 * (1 + s))
    let α : ℝ := (1 + s) / (c * s)
    let β : ℝ := -1 / (c * s)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Finset.univ.sum fun k : Fin 3 => ((a k : ℝ) : ℂ) • pauli k
    let M : Matrix (Fin 2) (Fin 2) ℂ := (α : ℂ) • id2 + (β : ℂ) • A
    obtain ⟨hM_herm, hM_sq, hM_pauli_M⟩ := filter_pauli_alg a aNormSq rfl hs_sq_pos
    let Mfull : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
      kron4 (fun q => if q = 0 then M else id2)
    have hMfull_herm : ∀ u v, Mfull u v = star (Mfull v u) := fun u v =>
      kron4_herm _ (fun q p r => by
        split_ifs
        · exact hM_herm p r
        · exact id2_herm p r) u v
    let ρ' : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := Mfull * ρ * Mfull
    have hρ'_psd := conj_psd ρ Mfull hρ_psd hMfull_herm
    have hkron_sum : ∀ (g : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
        kron4 (fun q => if q = 0 then A else g q) =
        Finset.univ.sum fun k : Fin 3 =>
          ((a k : ℝ) : ℂ) • kron4 (fun q => if q = 0 then pauli k else g q) := by
      intro g
      ext u v
      simp only [kron4, A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
      simp only [ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
      simp only [ite_true]
      have hrest :
          (Finset.univ.erase (0 : Fin 4)).prod (fun q => (if q = 0 then ∑ k : Fin 3, ((a k : ℝ) : ℂ) • pauli k else g q) (u q) (v q)) =
          (Finset.univ.erase (0 : Fin 4)).prod (fun q => (if q = 0 then pauli k else g q) (u q) (v q)) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        simp [Finset.ne_of_mem_erase hq]
      rw [hrest]
      ring
    have hρ'_tr : Matrix.trace ρ' = 1 := by
      have hcyc : Matrix.trace ρ' = Matrix.trace (ρ * (Mfull * Mfull)) := by
        simp only [ρ']
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [hcyc]
      have hMM : Mfull * Mfull =
          ((1 / s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) +
          ((-1 / s ^ 2 : ℝ) : ℂ) • (Finset.univ.sum fun k : Fin 3 =>
            ((a k : ℝ) : ℂ) • kron4 (fun q => if q = 0 then pauli k else id2)) := by
        have h1 : Mfull * Mfull = kron4 (fun q => if q = 0 then M * M else id2) := by
          simp only [Mfull, kron4_mul]
          congr 1; ext q p r; by_cases h0 : q = 0 <;> simp [h0, id2_eq_one]
        rw [h1, hM_sq, kron4_add_at (fun _ => id2) 0, kron4_smul_zero, kron4_smul_zero, hkron_sum]
        have hid : kron4 (fun q : Fin 4 => if q = 0 then id2 else id2) = 1 := by
          simpa using kron4_one
        rw [hid]
      rw [hMM, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, hρ_tr, Finset.mul_sum, Matrix.trace_sum]
      have hsum_tr : (Finset.univ.sum fun k : Fin 3 =>
          Matrix.trace (ρ * (((a k : ℝ) : ℂ) • kron4 (fun q => if q = 0 then pauli k else id2)))) =
          ((aNormSq : ℝ) : ℂ) := by
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, aNormSq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hG_herm : ∀ u v, kron4 (fun q => if q = 0 then pauli k else id2) u v =
            star (kron4 (fun q => if q = 0 then pauli k else id2) v u) := fun u v =>
          kron4_herm _ (fun q p r => by
            split_ifs
            · exact pauli_herm k p r
            · exact id2_herm p r) u v
        rw [trace_mul_herm_eq_re ρ _ hρ_herm hG_herm]
        have ha_eq : (Matrix.trace (ρ * kron4 (fun q => if q = 0 then pauli k else id2))).re = a k :=
          (hexpect_eq _).symm
        rw [ha_eq]
        push_cast; ring
      rw [hsum_tr]
      simp only [smul_eq_mul, mul_one]
      have hreal : (1 / s ^ 2 : ℝ) + (-1 / s ^ 2 : ℝ) * aNormSq = 1 := by
        field_simp [hs_ne]
        linarith [hs_sq]
      exact_mod_cast hreal
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i k => (if i = k then 1 / s else 0) + a i * a k / ((1 + s) * s ^ 2)
    have ha_sum_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 - s ^ 2 := by
      have ha_sum : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = aNormSq := by
        simp [aNormSq, Fin.sum_univ_three]
      linarith [hs_sq]
    have hL_det : L.det = 1 / (1 - aNormSq) ^ 2 := by
      rw [← hs_sq]
      exact filter_L_det a s hs_ne h1s_ne ha_sum_sq
    let Ttilde : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x i j =>
        (Matrix.trace (ρ' * kron4 (fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2))).re
    let centered : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x i j =>
        (expect fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2) -
          a i * (expect fun q => if q = x.succ then pauli j else id2)
    have hT_eq : ∀ x : Fin 3, Ttilde x = L * centered x := by
      intro x
      ext i j
      simp only [Ttilde, L, centered]
      have hcyc : Matrix.trace (ρ' * kron4 (fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2)) =
          Matrix.trace (ρ * (Mfull * kron4 (fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2) * Mfull)) := by
        simp only [ρ']
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hcyc]
      let g : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
        fun q => if q = x.succ then pauli j else id2
      have hM_O_M : Mfull * kron4 (fun q => if q = 0 then pauli i else g q) * Mfull =
          ((-a i / s ^ 2 : ℝ) : ℂ) • kron4 (fun q => if q = 0 then id2 else g q) +
          ((1 / s : ℝ) : ℂ) • kron4 (fun q => if q = 0 then pauli i else g q) +
          ((a i / ((1 + s) * s ^ 2) : ℝ) : ℂ) • (Finset.univ.sum fun k : Fin 3 =>
            ((a k : ℝ) : ℂ) • kron4 (fun q => if q = 0 then pauli k else g q)) := by
        have h1 : Mfull * kron4 (fun q => if q = 0 then pauli i else g q) * Mfull =
            kron4 (fun q => if q = 0 then M * pauli i * M else g q) := by
          simp only [Mfull, kron4_mul]
          congr 1; ext q p r
          by_cases h0 : q = 0
          · simp [h0]
          · simp [h0, id2_eq_one]
        rw [h1, hM_pauli_M i, kron4_add_at g 0, kron4_add_at g 0,
          kron4_smul_zero, kron4_smul_zero, kron4_smul_zero, hkron_sum g]
      have hobs_eq : (fun q : Fin 4 => if q = 0 then pauli i else if q = x.succ then pauli j else id2) =
          (fun q : Fin 4 => if q = 0 then pauli i else g q) := rfl
      rw [hobs_eq, hM_O_M, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Finset.mul_sum, Matrix.trace_sum]
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_sum]
      have hb_eq : (Matrix.trace (ρ * kron4 (fun q => if q = 0 then id2 else g q))).re =
          expect (fun q => if q = x.succ then pauli j else id2) := by
        have hg0 : kron4 (fun q => if q = 0 then id2 else g q) =
            kron4 (fun q => if q = x.succ then pauli j else id2) := by
          congr 1; ext q p r
          by_cases h0 : q = 0
          · simp [g, h0, (Fin.succ_ne_zero x).symm]
          · simp [g, h0]
        rw [hg0]
        exact (hexpect_eq (fun q => if q = x.succ then pauli j else id2)).symm
      have hT_entry : ∀ k : Fin 3,
          (Matrix.trace (ρ * kron4 (fun q => if q = 0 then pauli k else g q))).re =
          expect (fun q => if q = 0 then pauli k else if q = x.succ then pauli j else id2) :=
        fun k => (hexpect_eq _).symm
      simp_rw [hb_eq, hT_entry]
      let b_j := expect (fun q => if q = x.succ then pauli j else id2)
      let T_k : Fin 3 → ℝ := fun k =>
        expect (fun q => if q = 0 then pauli k else if q = x.succ then pauli j else id2)
      exact filter_entry_eq a T_k b_j s hs_ne h1s_ne ha_sum_sq i
    have hvol_eq : ∀ x : Fin 3,
        abs (Matrix.det (centered x)) / (1 - aNormSq) ^ 2 = |(Ttilde x).det| := by
      intro x
      rw [hT_eq x, Matrix.det_mul, abs_mul, hL_det,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 - aNormSq) ^ 2)]
      ring
    have hbound_each : ∀ x : Fin 3,
        Real.rpow (@ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1)) 0
          (abs (Matrix.det (centered x)) / (1 - aNormSq) ^ 2)) ((2 : ℝ) / 3) ≤
        (Finset.univ.sum fun i : Fin 3 => Finset.univ.sum fun j : Fin 3 => (Ttilde x i j) ^ 2) / 3 := by
      intro x
      simp only [ha1, ite_false, hvol_eq x]
      exact abs_det_rpow_le_frob_div_three (Ttilde x)
    have hpair := pair_corr_sum_le_three ρ' hρ'_psd hρ'_tr
    have hsum_le : (Finset.univ.sum fun x : Fin 3 =>
        Real.rpow (@ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1)) 0
          (abs (Matrix.det (centered x)) / (1 - aNormSq) ^ 2)) ((2 : ℝ) / 3)) ≤
        (Finset.univ.sum fun x : Fin 3 =>
          (Finset.univ.sum fun i : Fin 3 => Finset.univ.sum fun j : Fin 3 => (Ttilde x i j) ^ 2) / 3) :=
      Finset.sum_le_sum fun x _ => hbound_each x
    rw [← Finset.sum_div] at hsum_le
    have hfinal : (Finset.univ.sum fun x : Fin 3 =>
        Real.rpow (@ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1)) 0
          (abs (Matrix.det (centered x)) / (1 - aNormSq) ^ 2)) ((2 : ℝ) / 3)) ≤ 1 := by
      linarith
    exact hfinal
