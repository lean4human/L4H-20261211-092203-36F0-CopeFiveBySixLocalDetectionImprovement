import Mathlib

def wishpool_target_prop : Prop :=
  let isNoSignalling (p : Fin 5 → Fin 6 → Bool → Bool → ℝ) : Prop :=
    (∀ x y a b, 0 ≤ p x y a b) ∧
    (∀ x y, Finset.univ.sum (fun a : Bool =>
      Finset.univ.sum (fun b : Bool => p x y a b)) = 1) ∧
    (∀ x y yPrime a, Finset.univ.sum (fun b : Bool => p x y a b) =
      Finset.univ.sum (fun b : Bool => p x yPrime a b)) ∧
    (∀ x xPrime y b, Finset.univ.sum (fun a : Bool => p x y a b) =
      Finset.univ.sum (fun a : Bool => p xPrime y a b))
  let lossy (eta : ℝ) (p : Fin 5 → Fin 6 → Bool → Bool → ℝ)
      (x : Fin 5) (y : Fin 6) (a b : Option Bool) : ℝ :=
    match a, b with
    | some a, some b => eta ^ 2 * p x y a b
    | some a, none => eta * (1 - eta) * Finset.univ.sum (fun b : Bool => p x y a b)
    | none, some b => eta * (1 - eta) * Finset.univ.sum (fun a : Bool => p x y a b)
    | none, none => (1 - eta) ^ 2
  let isLocal (q : Fin 5 → Fin 6 → Option Bool → Option Bool → ℝ) : Prop :=
    ∃ w : ((Fin 5 → Option Bool) × (Fin 6 → Option Bool)) → ℝ,
      (∀ s, 0 ≤ w s) ∧
      (Finset.univ.sum w = 1) ∧
      (∀ x y a b, q x y a b = Finset.univ.sum (fun s =>
        w s * (if s.1 x = a ∧ s.2 y = b then 1 else 0)))
  ∃ eta : ℝ, (3 : ℝ) / 7 < eta ∧ eta ≤ 1 ∧
    ∀ p : Fin 5 → Fin 6 → Bool → Bool → ℝ,
      isNoSignalling p → isLocal (lossy eta p)
