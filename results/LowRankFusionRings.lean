module

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankThree.MainTheorem

/-! # Based Grothendieck rings of complex fusion categories of ranks two and three -/

-- In rank two, the nonunit simple class x satisfies x² = 1 or x² = 1 + x.
-- The resulting isomorphism sends the generator of the model ring to x.
#check CatLib.RankTwo.classification

-- In rank three, exactly one of the five based rings occurs for a given category.
-- The category admits a spherical structure, and every row has a unitary realization.
#check CatLib.RankThree.theorem_1_1
