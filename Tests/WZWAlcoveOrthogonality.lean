import CatLib.Modular.WZW.AlcoveOrthogonality

open CatLib.WZW CatLib.WZW.DynkinType

variable {t : DynkinType} {k : ℕ} {h : t.LongestAction k}

example (hc : h.SurvivingClosed) (hd : ∀ a : Weight t k, h.dimension a = (a.qdim : ℂ))
    (a b : Weight t k) : a.actualCharacter b = t.character k a.val b :=
  a.actualCharacter_eq b (hc.characters hd a)

#print axioms characters_of_orthogonal
#print axioms LongestAction.SurvivingClosed.characters
