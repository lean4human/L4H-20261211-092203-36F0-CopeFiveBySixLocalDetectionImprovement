import AllPR

namespace Detection

def postprocess (q : LossyBox) (f : Fin 5 → Option Bool → Option Bool) (g : Fin 6 → Option Bool → Option Bool) : LossyBox :=
  fun x y a b => ∑ a' : Option Bool, ∑ b' : Option Bool,
    q x y a' b' * (if f x a'=a ∧ g y b'=b then 1 else 0)

theorem postprocess_ensemble {ι : Type} [Fintype ι] (q : LossyBox) (w : ι → ℝ) (r : ι → Strategy)
    (hw : ∀ t, 0 ≤ w t) (hW : ∑ t,w t=1)
    (hq : ∀ x y a b, q x y a b = ∑ t,w t*indicator (r t) x y a b)
    (f : Fin 5 → Option Bool → Option Bool) (g : Fin 6 → Option Bool → Option Bool) :
    isLocal (postprocess q f g) := by
  classical
  let s : ι → Strategy := fun t => (fun x => f x ((r t).1 x),fun y => g y ((r t).2 y))
  apply local_of_ensemble w s hw hW
  intro x y a b
  unfold postprocess
  simp only [hq, indicator, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Option Bool))) (t := (Finset.univ : Finset ι))]
  apply Finset.sum_congr rfl
  intro t ht
  have h₁ (a' : Option Bool) : (∑ b' : Option Bool, w t * (if (r t).1 x = a' ∧ (r t).2 y = b' then 1 else 0) *
      (if f x a' = a ∧ g y b' = b then 1 else 0)) =
      w t * (if (r t).1 x=a' ∧ f x a'=a ∧ g y ((r t).2 y)=b then 1 else 0) := by
    rw [Finset.sum_eq_single ((r t).2 y)]
    · by_cases ha : (r t).1 x=a' <;> by_cases hb : f x a'=a ∧ g y ((r t).2 y)=b <;> simp [ha,hb]
    · intro u hu hne; simp [Ne.symm hne]
    · simp
  rw [Finset.sum_comm]
  simp_rw [h₁]
  rw [Finset.sum_eq_single ((r t).1 x)]
  · simp [s]
  · intro u hu hne; simp [Ne.symm hne]
  · simp

theorem local_postprocess {q : LossyBox} (h : isLocal q) (f : Fin 5 → Option Bool → Option Bool)
    (g : Fin 6 → Option Bool → Option Bool) : isLocal (postprocess q f g) := by
  obtain ⟨w,hw,hW,hq⟩ := h
  exact postprocess_ensemble q w id hw hW hq f g

def overrideOutcome (fixed sign : Bool) (a : Option Bool) : Option Bool :=
  a.map fun u => if fixed then sign else u

noncomputable def partialPair (da db sa sb parity a b : Bool) : ℝ :=
  if da then
    if db then (if a=sa ∧ b=sb then 1 else 0)
    else (if a=sa then 1/2 else 0)
  else if db then (if b=sb then 1/2 else 0)
  else if (a != b)=parity then 1/2 else 0

noncomputable def partialBox (da : Fin 5 → Bool) (db : Fin 6 → Bool) (sa : Fin 5 → Bool) (sb : Fin 6 → Bool)
    (parity : Pattern) : Box := fun x y a b => partialPair (da x) (db y) (sa x) (sb y) (parity x y) a b

theorem partial_left (da db sa sb parity a : Bool) :
    ∑ b : Bool, partialPair da db sa sb parity a b = if da then (if a=sa then 1 else 0) else 1/2 := by
  cases da <;> cases db <;> cases sa <;> cases sb <;> cases parity <;> cases a <;> norm_num [partialPair]

theorem partial_right (da db sa sb parity b : Bool) :
    ∑ a : Bool, partialPair da db sa sb parity a b = if db then (if b=sb then 1 else 0) else 1/2 := by
  cases da <;> cases db <;> cases sa <;> cases sb <;> cases parity <;> cases b <;> norm_num [partialPair]

noncomputable def lossyPair (eta : ℝ) (p : Bool → Bool → ℝ) (a b : Option Bool) : ℝ :=
  match a,b with
  | some a, some b => eta^2 * p a b
  | some a, none => eta*(1-eta)*(∑ b : Bool,p a b)
  | none, some b => eta*(1-eta)*(∑ a : Bool,p a b)
  | none, none => (1-eta)^2

theorem lossy_pair (eta : ℝ) (p : Box) (x : Fin 5) (y : Fin 6) (a b : Option Bool) :
    lossy eta p x y a b = lossyPair eta (p x y) a b := by cases a <;> cases b <;> rfl

theorem partial_pair_loss_false_false (eta : ℝ) (sa sb parity : Bool) (a b : Option Bool) :
    lossyPair eta (partialPair false false sa sb parity) a b = ∑ a' : Option Bool, ∑ b' : Option Bool,
      lossyPair eta (fun a b => if (a != b)=parity then 1/2 else 0) a' b' *
        (if overrideOutcome false sa a'=a ∧ overrideOutcome false sb b'=b then 1 else 0) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases sa <;> cases sb <;> cases parity <;>
    norm_num [lossyPair,partialPair,overrideOutcome,Fintype.sum_option]

theorem partial_pair_loss_false_true (eta : ℝ) (sa sb parity : Bool) (a b : Option Bool) :
    lossyPair eta (partialPair false true sa sb parity) a b = ∑ a' : Option Bool, ∑ b' : Option Bool,
      lossyPair eta (fun a b => if (a != b)=parity then 1/2 else 0) a' b' *
        (if overrideOutcome false sa a'=a ∧ overrideOutcome true sb b'=b then 1 else 0) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases sa <;> cases sb <;> cases parity <;>
    norm_num [lossyPair,partialPair,overrideOutcome,Fintype.sum_option]
  all_goals ring

theorem partial_pair_loss_true_false (eta : ℝ) (sa sb parity : Bool) (a b : Option Bool) :
    lossyPair eta (partialPair true false sa sb parity) a b = ∑ a' : Option Bool, ∑ b' : Option Bool,
      lossyPair eta (fun a b => if (a != b)=parity then 1/2 else 0) a' b' *
        (if overrideOutcome true sa a'=a ∧ overrideOutcome false sb b'=b then 1 else 0) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases sa <;> cases sb <;> cases parity <;>
    norm_num [lossyPair,partialPair,overrideOutcome,Fintype.sum_option]
  all_goals ring

theorem partial_pair_loss_true_true (eta : ℝ) (sa sb parity : Bool) (a b : Option Bool) :
    lossyPair eta (partialPair true true sa sb parity) a b = ∑ a' : Option Bool, ∑ b' : Option Bool,
      lossyPair eta (fun a b => if (a != b)=parity then 1/2 else 0) a' b' *
        (if overrideOutcome true sa a'=a ∧ overrideOutcome true sb b'=b then 1 else 0) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases sa <;> cases sb <;> cases parity <;>
    norm_num [lossyPair,partialPair,overrideOutcome,Fintype.sum_option]
  all_goals ring

theorem partial_pair_loss (eta : ℝ) (da db sa sb parity : Bool) (a b : Option Bool) :
    lossyPair eta (partialPair da db sa sb parity) a b = ∑ a' : Option Bool, ∑ b' : Option Bool,
      lossyPair eta (fun a b => if (a != b)=parity then 1/2 else 0) a' b' *
        (if overrideOutcome da sa a'=a ∧ overrideOutcome db sb b'=b then 1 else 0) := by
  cases da <;> cases db
  · exact partial_pair_loss_false_false _ _ _ _ _ _
  · exact partial_pair_loss_false_true _ _ _ _ _ _
  · exact partial_pair_loss_true_false _ _ _ _ _ _
  · exact partial_pair_loss_true_true _ _ _ _ _ _

theorem local_partial (da : Fin 5 → Bool) (db : Fin 6 → Bool) (sa : Fin 5 → Bool) (sb : Fin 6 → Bool)
    (parity : Pattern) : isLocal (lossy (13/30) (partialBox da db sa sb parity)) := by
  have he : lossy (13/30) (partialBox da db sa sb parity) =
      postprocess (lossy (13/30) (pr parity)) (fun x => overrideOutcome (da x) (sa x))
        (fun y => overrideOutcome (db y) (sb y)) := by
    funext x y a b
    simp only [postprocess,lossy_pair]
    exact partial_pair_loss _ _ _ _ _ _ _ _
  rw [he]
  exact local_postprocess (allPR parity) _ _

end Detection
