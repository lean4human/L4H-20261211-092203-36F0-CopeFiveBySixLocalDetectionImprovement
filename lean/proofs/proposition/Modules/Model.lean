import Mathlib

namespace Detection

abbrev Box := Fin 5 → Fin 6 → Bool → Bool → ℝ
abbrev LossyBox := Fin 5 → Fin 6 → Option Bool → Option Bool → ℝ
abbrev Strategy := (Fin 5 → Option Bool) × (Fin 6 → Option Bool)
abbrev Pattern := Fin 5 → Fin 6 → Bool

def isNoSignalling (p : Box) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧
  (∀ x y, ∑ a : Bool, ∑ b : Bool, p x y a b = 1) ∧
  (∀ x y yPrime a, ∑ b : Bool, p x y a b = ∑ b : Bool, p x yPrime a b) ∧
  (∀ x xPrime y b, ∑ a : Bool, p x y a b = ∑ a : Bool, p xPrime y a b)

def lossy (eta : ℝ) (p : Box) : LossyBox := fun x y a b =>
  match a, b with
  | some a, some b => eta ^ 2 * p x y a b
  | some a, none => eta * (1-eta) * ∑ b : Bool, p x y a b
  | none, some b => eta * (1-eta) * ∑ a : Bool, p x y a b
  | none, none => (1-eta)^2

def isLocal (q : LossyBox) : Prop :=
  ∃ w : Strategy → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    ∀ x y a b, q x y a b = ∑ s, w s * (if s.1 x = a ∧ s.2 y = b then 1 else 0)

noncomputable def pr (f : Pattern) : Box := fun x y a b => if (a != b) = f x y then 1/2 else 0

def indicator (s : Strategy) (x : Fin 5) (y : Fin 6) (a b : Option Bool) : ℝ :=
  if s.1 x = a ∧ s.2 y = b then 1 else 0

theorem pr_marginal_left (f : Pattern) (x : Fin 5) (y : Fin 6) (a : Bool) :
    ∑ b : Bool, pr f x y a b = 1/2 := by
  cases a <;> cases h : f x y <;> simp [pr, h]

theorem pr_marginal_right (f : Pattern) (x : Fin 5) (y : Fin 6) (b : Bool) :
    ∑ a : Bool, pr f x y a b = 1/2 := by
  cases b <;> cases h : f x y <;> simp [pr, h]

theorem ensemble_pushforward {ι σ : Type} [Fintype ι] [Fintype σ]
    (w : ι → ℝ) (s : ι → σ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) :
    ∃ v : σ → ℝ, (∀ t,0≤v t) ∧ (∑ t,v t=1) ∧
      ∀ f : σ → ℝ, (∑ i,w i*f (s i)) = ∑ t,v t*f t := by
  classical
  let v : σ → ℝ := fun t => ∑ i, if s i=t then w i else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro t
    exact Finset.sum_nonneg (fun i _ => by split <;> simp [hw i])
  · unfold v
    rw [Finset.sum_comm]
    simpa using hsum
  · intro f
    unfold v
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    symm
    rw [Finset.sum_eq_single (s i)]
    · simp
    · intro t ht hne
      simp [Ne.symm hne]
    · simp

theorem local_of_ensemble {ι : Type} [Fintype ι] (w : ι → ℝ) (s : ι → Strategy)
    (hw : ∀ i,0 ≤ w i) (hsum : ∑ i, w i=1) (q : LossyBox)
    (hq : ∀ x y a b, q x y a b = ∑ i, w i * indicator (s i) x y a b) : isLocal q := by
  obtain ⟨v,hv,hs,hf⟩ := ensemble_pushforward w s hw hsum
  refine ⟨v,hv,hs,?_⟩
  intro x y a b
  exact (hq x y a b).trans (hf (fun t => indicator t x y a b))

end Detection
