import CatLib.Modular.WZW.TypeE8Complete

open CatLib CatLib.WZW CatLib.WZW.DynkinType CatLib.WZW.TypeE8

example (H : ∀ {k : ℕ} (hk : 2 ≤ k) (a : Weight E₈ k), Accurate a ∧ Solved hk a) (k : ℕ) :
    Nonempty (ModularTensorCategory ℂ (closed_of_rows H k).Supported) :=
  ⟨(closed_of_rows H k).modular⟩

#print axioms eq_vacuum_of_lt_two
#print axioms closed_of_rows
#print axioms dimension_of_rows
#print axioms characters_of_rows
