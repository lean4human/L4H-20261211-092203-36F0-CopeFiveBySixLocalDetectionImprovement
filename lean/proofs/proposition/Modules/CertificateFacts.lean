import Certificates

namespace Detection

variable (c : Certificate)

theorem weightSum_eq_sum (rs : List Rectangle) (f : Rectangle → Bool) :
    weightSum rs f = ∑ i : Fin rs.length, if f (rs.get i) then (rs.get i).weight else 0 := by
  unfold weightSum
  calc
    _ = ((List.ofFn rs.get).map (fun r => if f r then r.weight else 0)).sum :=
      congrArg (fun l : List Rectangle => (l.map fun r => if f r then r.weight else 0).sum) (List.ofFn_get rs).symm
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem valid_total (h : valid c = true) : 0 < c.total := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  tauto

theorem valid_mass (h : valid c = true) : weightSum c.terms (fun _ => true) = c.total := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  tauto

theorem valid_left (h : valid c = true) (x : Fin 5) :
    30 * weightSum c.terms (fun r => bit r.alice x) = 13*c.total := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hl : (List.range 5).all (fun x => 30 * weightSum c.terms (fun r => bit r.alice x) == 13 * c.total) = true := by tauto
  exact beq_iff_eq.mp (List.all_eq_true.mp hl x (List.mem_range.mpr x.isLt))

theorem valid_right (h : valid c = true) (y : Fin 6) :
    30 * weightSum c.terms (fun r => bit r.bob y) = 13*c.total := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hl : (List.range 6).all (fun y => 30 * weightSum c.terms (fun r => bit r.bob y) == 13*c.total) = true := by tauto
  exact beq_iff_eq.mp (List.all_eq_true.mp hl y (List.mem_range.mpr y.isLt))

theorem valid_both (h : valid c = true) (x : Fin 5) (y : Fin 6) :
    900 * weightSum c.terms (fun r => bit r.alice x && bit r.bob y) = 169*c.total := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hl : (List.range 5).all (fun x => (List.range 6).all (fun y =>
      900 * weightSum c.terms (fun r => bit r.alice x && bit r.bob y) == 169 * c.total)) = true := by tauto
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hl x (List.mem_range.mpr x.isLt)) y (List.mem_range.mpr y.isLt))

theorem valid_parity (h : valid c = true) (r : Rectangle) (hr : r ∈ c.terms) (x : Fin 5) (y : Fin 6)
    (ha : bit r.alice x = true) (hb : bit r.bob y = true) :
    (bit r.aliceValue x != bit r.bobValue y) = entry c.cols x y := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hl : c.terms.all (compatible c.cols) = true := by tauto
  have he := List.all_eq_true.mp hl r hr
  unfold compatible at he
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp he x (List.mem_range.mpr x.isLt)) y (List.mem_range.mpr y.isLt)
  simpa [ha,hb] using hxy

end Detection
