import Mathlib

namespace Detection

def stepTable : List (List (Fin 16)) := [
  [1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14],
  [2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13],
  [4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11],
  [8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],
  [0,15,2,13,4,11,6,9,8,7,10,5,12,3,14,1],
  [0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15],
  [0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15],
  [0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]]

def step (g : Fin 8) (a : Fin 16) : Fin 16 := (stepTable[g.val]?.getD [])[a.val]?.getD 0

def applyMoves : List (Fin 8) → List (Fin 16) → List (Fin 16)
  | [], l => l
  | g::gs, l => applyMoves gs (l.map (step g))

inductive Orbit : List (Fin 16) → List (Fin 16) → Prop
  | perm {l m} : l.Perm m → Orbit l m
  | map (l) (g : Fin 8) : Orbit l (l.map (step g))
  | trans {l m n} : Orbit l m → Orbit m n → Orbit l n

theorem orbit_refl (l : List (Fin 16)) : Orbit l l := Orbit.perm (List.Perm.refl l)

theorem orbit_length {l m : List (Fin 16)} (h : Orbit l m) : l.length = m.length := by
  induction h with
  | perm hp => exact hp.length_eq
  | map l g => simp
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem orbit_cons {l m : List (Fin 16)} (h : Orbit l m) (a : Fin 16) : ∃ b : Fin 16, Orbit (a::l) (b::m) := by
  induction h generalizing a with
  | perm hp => exact ⟨a, Orbit.perm (hp.cons a)⟩
  | map l g => exact ⟨step g a, Orbit.map (a::l) g⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨b,hb⟩ := ih1 a
    obtain ⟨c,hc⟩ := ih2 b
    exact ⟨c, Orbit.trans hb hc⟩

theorem orbit_applyMoves (gs : List (Fin 8)) (l : List (Fin 16)) : Orbit l (applyMoves gs l) := by
  induction gs generalizing l with
  | nil => exact orbit_refl l
  | cons g gs ih => exact Orbit.trans (Orbit.map l g) (ih _)

def insertOrdered (a : Fin 16) : List (Fin 16) → List (Fin 16)
  | [] => [a]
  | b::l => if a.val ≤ b.val then a::b::l else b::insertOrdered a l

def sortColumns : List (Fin 16) → List (Fin 16)
  | [] => []
  | a::l => insertOrdered a (sortColumns l)

theorem insertOrdered_perm (a : Fin 16) (l : List (Fin 16)) : (a::l).Perm (insertOrdered a l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [insertOrdered]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap b a l).trans (ih.cons b)

theorem sortColumns_perm (l : List (Fin 16)) : l.Perm (sortColumns l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (ih.cons a).trans (insertOrdered_perm _ _)

end Detection
