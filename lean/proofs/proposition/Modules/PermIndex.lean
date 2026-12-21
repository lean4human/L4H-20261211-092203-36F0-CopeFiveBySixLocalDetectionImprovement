import Mathlib

namespace Detection

def extendEquiv {n m : Nat} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem perm_get {α : Type} {l m : List α} (h : l.Perm m) :
    ∃ e : Fin l.length ≃ Fin m.length, ∀ i, l.get i = m.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons a hp ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨extendEquiv e,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [extendEquiv] using he j
  | swap a b l =>
    let i₀ : Fin (l.length+1+1) := ⟨0,by omega⟩
    let i₁ : Fin (l.length+1+1) := ⟨1,by omega⟩
    refine ⟨Equiv.swap i₀ i₁,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (b :: a :: l).get i₀ = (a :: b :: l).get ((Equiv.swap i₀ i₁) i₀)
      rw [Equiv.swap_apply_left]; rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · change (b :: a :: l).get i₁ = (a :: b :: l).get ((Equiv.swap i₀ i₁) i₁)
        rw [Equiv.swap_apply_right]; rfl
      · have h0 : k.succ.succ ≠ i₀ := by intro h; have := congrArg Fin.val h; simp [i₀] at this
        have h1 : k.succ.succ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₁] at this
        change (b :: a :: l).get k.succ.succ = (a :: b :: l).get ((Equiv.swap i₀ i₁) k.succ.succ)
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        rfl
  | trans hp hq ih1 ih2 =>
    obtain ⟨e,he⟩ := ih1
    obtain ⟨f,hf⟩ := ih2
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

end Detection
