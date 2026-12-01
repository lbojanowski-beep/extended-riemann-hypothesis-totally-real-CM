module

public import Lib.Speed
public import TauCeti.Combinatorics.GridPath.TwoGrid

/-!
# Monotone paths through two square grids, and their turns

Project aliases in `New` for `TauCeti.GridPath` and `TauCeti.TwoGridPath`, together with
`TauCeti.TwoGridPath.Turn.exists_corner` which combines the `i < j` and `j < i` cases.
-/

@[expose] public section

namespace TauCeti.TwoGridPath.Turn

/-- For `i < j`, a turn at `(i, j)` replaces a down-right corner in `Γ.half false`.
In the reflected half the same corner is recorded at `(j, i)`. -/
lemma exists_corner {m i j : ℕ} {Γ Γ' : TwoGridPath m} {z : Bool}
    (h_turn : Γ.Turn (bif z then (j, i) else (i, j)) Γ') (hij : i < j) :
    ∃ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half z = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ := by
  cases z with
  | false => exact h_turn.exists_half_false_eq_of_lt hij
  | true => exact h_turn.exists_half_true_eq_of_gt hij

end TauCeti.TwoGridPath.Turn

namespace New

export TauCeti (GridPath TwoGridPath)

namespace GridPath
export TauCeti.GridPath (nil down right append column row squares column_self column_of_lt
  le_and_le eq_row squares_append bounds_of_mem_squares squares_row
  notMem_squares_down_right_append squares_right_down_append exists_corner_or_eq_down_or_eq)
end GridPath

namespace TwoGridPath
export TauCeti.TwoGridPath (first last Turn squares mem_squares diagonalIndex_le squares_subset
  squares_first squares_last exists_turn turn_induction)
end TwoGridPath

end New

end
