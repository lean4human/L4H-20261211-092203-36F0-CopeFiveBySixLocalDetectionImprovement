import OrbitCover
import PermIndex
import Relabel
import Certificates

namespace Detection

def columnBit (a : Fin 16) (x : Fin 5) : Bool := bit (a.val*2) x.val

def rowIndex (g : Fin 8) (x : Fin 5) : Fin 5 :=
  if g.val < 4 then x else
    if x.val = g.val-4 then Fin.ofNat 5 (g.val-3) else
    if x.val = g.val-3 then Fin.ofNat 5 (g.val-4) else x

def rowFlip (g : Fin 8) (x : Fin 5) : Bool := g.val < 4 && x.val == g.val+1

def columnFlip (g : Fin 8) (a : Fin 16) : Bool := columnBit a (rowIndex g 0)

theorem step_physical : ∀ (g : Fin 8) (a : Fin 16) (x : Fin 5),
    columnBit a x = ((columnBit (step g a) (rowIndex g x) != rowFlip g x) != columnFlip g a) := by decide

def listPattern (l : List (Fin 16)) : Pattern := fun x y => columnBit (l[y.val]?.getD 0) x

theorem listPattern_get (l : List (Fin 16)) (hl : l.length=6) (x : Fin 5) (y : Fin 6) :
    listPattern l x y = columnBit (l.get ⟨y.val,by omega⟩) x := by
  unfold listPattern
  rw [List.getElem?_eq_getElem (by omega : y.val < l.length)]
  rfl

theorem local_perm {l m : List (Fin 16)} (h : l.Perm m) (hl : l.length=6)
    (hm : isLocal (lossy (13/30) (pr (listPattern m)))) : isLocal (lossy (13/30) (pr (listPattern l))) := by
  have hm' : m.length=6 := h.length_eq.symm.trans hl
  obtain ⟨e,he⟩ := perm_get h
  let cy : Fin 6 → Fin 6 := fun y => ⟨(e ⟨y.val,by omega⟩).val,by have := (e ⟨y.val,by omega⟩).isLt; omega⟩
  have hpat : listPattern l = relabel (listPattern m) id cy (fun _ => false) (fun _ => false) := by
    funext x y
    rw [listPattern_get l hl, relabel]
    simp only [id_eq, Bool.bne_false]
    rw [listPattern_get m hm']
    congr 1
    exact he ⟨y.val,by omega⟩
  rw [hpat]
  exact local_relabel _ _ _ _ _ hm

theorem local_step (l : List (Fin 16)) (hl : l.length=6) (g : Fin 8)
    (hm : isLocal (lossy (13/30) (pr (listPattern (l.map (step g)))))) :
    isLocal (lossy (13/30) (pr (listPattern l))) := by
  have hpat : listPattern l = relabel (listPattern (l.map (step g))) (rowIndex g) id (rowFlip g)
      (fun y => columnFlip g (l[y.val]?.getD 0)) := by
    funext x y
    unfold listPattern relabel
    simp only [id_eq,List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega : y.val < l.length)]
    exact step_physical g _ x
  rw [hpat]
  exact local_relabel _ _ _ _ _ hm

theorem local_orbit {l m : List (Fin 16)} (h : Orbit l m) (hl : l.length=6)
    (hm : isLocal (lossy (13/30) (pr (listPattern m)))) : isLocal (lossy (13/30) (pr (listPattern l))) := by
  induction h with
  | perm hp => exact local_perm hp hl hm
  | map l g => exact local_step l hl g hm
  | trans h1 h2 ih1 ih2 => exact ih1 hl (ih2 ((orbit_length h1).symm.trans hl) hm)

end Detection
