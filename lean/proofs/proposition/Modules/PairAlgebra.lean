import Postprocess
import Threshold
import Mixture

namespace Detection

def parityFrom (sa sb z : Bool) : Bool := if z then (sa != sb) else !(sa != sb)

theorem partial_sign_sign (da db sa sb z : Bool) :
    partialPair da db sa sb (parityFrom sa sb z) sa sb =
      (if da && db then 1 else 0) + (if da && !db then 1/2 else 0) +
      (if !da && db then 1/2 else 0) + (if !da && !db && z then 1/2 else 0) := by
  cases da <;> cases db <;> cases sa <;> cases sb <;> cases z <;> norm_num [partialPair,parityFrom]

variable {M N : Type} [Fintype M] [Fintype N]

noncomputable def prob (w : M → ℝ) (A : M → Bool) : ℝ := ∑ m, if A m then w m else 0

theorem prob_oneOnly (w : M → ℝ) (A B : M → Bool) : prob w (fun m => A m && !B m) = prob w A-prob w (fun m => A m && B m) := by
  unfold prob
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  cases hA : A m <;> cases hB : B m <;> simp [hA,hB]

theorem prob_neither (w : M → ℝ) (A B : M → Bool) : prob w (fun m => !A m && !B m) = (∑ m,w m)-prob w A-prob w B+prob w (fun m => A m && B m) := by
  unfold prob
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  cases hA : A m <;> cases hB : B m <;> simp [hA,hB]

theorem partial_weighted (w : M → ℝ) (A : M → Bool) (r : ℝ) :
    (∑ m,w m * if A m then r else 0) = prob w A*r := by
  unfold prob
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  cases A m <;> simp

noncomputable def pairMix (w : M → ℝ) (v : N → ℝ) (A B : M → Bool) (Z : N → Bool) (sa sb a b : Bool) : ℝ :=
  ∑ m, ∑ n, (w m * v n) * partialPair (A m) (B m) sa sb (parityFrom sa sb (Z n)) a b

theorem pairMix_left (w : M → ℝ) (v : N → ℝ) (A B : M → Bool) (Z : N → Bool) (sa sb : Bool)
    (hw : ∑ m,w m=1) (hv : ∑ n,v n=1) : ∑ b : Bool,pairMix w v A B Z sa sb sa b = (1+prob w A)/2 := by
  unfold pairMix
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := (Finset.univ : Finset N)),← Finset.mul_sum,partial_left,ite_true]
  have he : (∑ m, ∑ n, (w m*v n)*(if A m then (1:ℝ) else 1/2)) = ∑ m,w m*(if A m then (1:ℝ) else 1/2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [show (∑ n, w m*v n*(if A m then (1:ℝ) else 1/2)) = w m*(∑ n,v n)*(if A m then (1:ℝ) else 1/2) by rw [Finset.mul_sum,Finset.sum_mul],hv,mul_one]
  rw [he]
  have hsum : (∑ m,w m*(if A m then (1:ℝ) else 1/2)) = (∑ m,w m)/2+prob w A/2 := by
    unfold prob
    rw [Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    cases A m with
    | false => simp [div_eq_mul_inv]
    | true => simp
  rw [hsum,hw]
  ring

theorem pairMix_right (w : M → ℝ) (v : N → ℝ) (A B : M → Bool) (Z : N → Bool) (sa sb : Bool)
    (hw : ∑ m,w m=1) (hv : ∑ n,v n=1) : ∑ a : Bool,pairMix w v A B Z sa sb a sb = (1+prob w B)/2 := by
  unfold pairMix
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := (Finset.univ : Finset N)),← Finset.mul_sum,partial_right,ite_true]
  have he : (∑ m, ∑ n, (w m*v n)*(if B m then (1:ℝ) else 1/2)) = ∑ m,w m*(if B m then (1:ℝ) else 1/2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [show (∑ n, w m*v n*(if B m then (1:ℝ) else 1/2)) = w m*(∑ n,v n)*(if B m then (1:ℝ) else 1/2) by rw [Finset.mul_sum,Finset.sum_mul],hv,mul_one]
  rw [he]
  have hsum : (∑ m,w m*(if B m then (1:ℝ) else 1/2)) = (∑ m,w m)/2+prob w B/2 := by
    unfold prob
    rw [Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    cases B m with
    | false => simp [div_eq_mul_inv]
    | true => simp
  rw [hsum,hw]
  ring

theorem partial_total (da db sa sb parity : Bool) : ∑ a : Bool,∑ b : Bool,partialPair da db sa sb parity a b=1 := by
  simp_rw [partial_left]
  cases da <;> cases sa <;> norm_num

theorem pairMix_total (w : M → ℝ) (v : N → ℝ) (A B : M → Bool) (Z : N → Bool) (sa sb : Bool)
    (hw : ∑ m,w m=1) (hv : ∑ n,v n=1) : ∑ a : Bool,∑ b : Bool,pairMix w v A B Z sa sb a b=1 := by
  unfold pairMix
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := (Finset.univ : Finset M)),Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := (Finset.univ : Finset N))]
  have ht (m : M) (n : N) : (∑ b : Bool, ∑ a : Bool, w m*v n*partialPair (A m) (B m) sa sb (parityFrom sa sb (Z n)) a b) = w m*v n := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [partial_total,mul_one]
  simp_rw [ht]
  simp [← Finset.mul_sum, hv, hw]

theorem pairMix_sign (w : M → ℝ) (v : N → ℝ) (A B : M → Bool) (Z : N → Bool) (sa sb : Bool)
    (_hw : ∑ m,w m=1) (hv : ∑ n,v n=1) :
    pairMix w v A B Z sa sb sa sb = (prob w A + prob w B)/2 + prob w (fun m => !A m && !B m)*prob v Z/2 := by
  unfold pairMix
  simp_rw [partial_sign_sign]
  have hinner (m : M) : (∑ n,(w m*v n)*((if A m && B m then (1:ℝ) else 0) + (if A m && !B m then 1/2 else 0) +
    (if !A m && B m then 1/2 else 0) + (if !A m && !B m && Z n then 1/2 else 0))) =
    w m * ((if A m && B m then 1 else 0) + (if A m && !B m then 1/2 else 0) +
      (if !A m && B m then 1/2 else 0) + (if !A m && !B m then prob v Z/2 else 0)) := by
    cases A m <;> cases B m <;> simp [← Finset.mul_sum,← Finset.sum_mul,hv]
    · unfold prob
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      cases Z n <;> simp [div_eq_mul_inv, mul_assoc]
  simp_rw [hinner, mul_add,Finset.sum_add_distrib]
  rw [partial_weighted w (fun m => A m && B m) 1,partial_weighted w (fun m => A m && !B m) (1/2),
      partial_weighted w (fun m => !A m && B m) (1/2),partial_weighted w (fun m => !A m && !B m) (prob v Z/2)]
  rw [prob_oneOnly w A B]
  have hc : prob w (fun m => !A m && B m) = prob w B - prob w (fun m => A m && B m) := by
    simpa only [Bool.and_comm] using prob_oneOnly w B A
  rw [hc]
  ring

end Detection
