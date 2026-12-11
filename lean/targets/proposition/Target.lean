import Mathlib

def wishpool_target_prop : Prop :=
  ∀ ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ,
    (∀ u v, ρ u v = star (ρ v u)) →
    (∀ z : (Fin 4 → Fin 2) → ℂ,
      0 ≤ (Finset.univ.sum fun u =>
        Finset.univ.sum fun v => star (z u) * ρ u v * z v).re) →
    Matrix.trace ρ = 1 →
    let id2 : Fin 2 → Fin 2 → ℂ := fun p q =>
      if p = q then 1 else 0
    let pauli : Fin 3 → Fin 2 → Fin 2 → ℂ := fun i p q =>
      if i = 0 then
        if p = q then 0 else 1
      else if i = 1 then
        if p = q then 0 else if p = 0 then -Complex.I else Complex.I
      else
        if p = q then (if p = 0 then 1 else -1) else 0
    let expect : (Fin 4 → Fin 2 → Fin 2 → ℂ) → ℝ := fun observable =>
      (Finset.univ.sum fun u : Fin 4 → Fin 2 =>
        Finset.univ.sum fun v : Fin 4 → Fin 2 =>
          ρ u v * (Finset.univ.prod fun q : Fin 4 => observable q (v q) (u q))).re
    let a : Fin 3 → ℝ := fun i =>
      expect fun q => if q = 0 then pauli i else id2
    let aNormSq : ℝ := Finset.univ.sum fun i : Fin 3 => a i ^ 2
    let volume : Fin 3 → ℝ := fun x =>
      let b : Fin 3 → ℝ := fun j =>
        expect fun q => if q = x.succ then pauli j else id2
      let centered : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
        (expect fun q => if q = 0 then pauli i else if q = x.succ then pauli j else id2) -
          a i * b j
      @ite ℝ (aNormSq = 1) (Classical.propDecidable (aNormSq = 1))
        0 (abs (Matrix.det centered) / (1 - aNormSq) ^ 2)
    (Finset.univ.sum fun x : Fin 3 => Real.rpow (volume x) ((2 : ℝ) / 3)) ≤ 1
