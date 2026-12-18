import Target
import AllDigits
import AllRows
import Bounds
import Bridge

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro witness
  obtain ⟨_, p, _, origin, tooLarge, inLattice, allowed⟩ := witness
  have bound := Packing.card_at_most_twenty_five Packing.allRowsChecked
    Packing.allDigitsChecked Packing.rootBound p ⟨0, origin⟩
    (fun x hx => (inLattice x hx).1) allowed
  exact (Nat.not_lt_of_ge bound) tooLarge
