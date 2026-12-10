module

public import CatLib.Witt

/-! # Witt classes, Lagrangian algebras and anisotropic reduction -/

-- The generators are actual nondegenerate braided fusion categories over `k`.
-- Complementary embeddings exhibit a product on any Deligne model.
#check CatLib.Witt.Model
#check CatLib.Witt.Product.factorization
#check CatLib.WittGroup
#check CatLib.Witt.classOf
#check CatLib.Witt.existsUnique_descend
#check CatLib.Witt.of_equivalence

-- `[Vec] = 0`, `[C ⊠ D] = [C] + [D]`, `[Cʳᵉᵛ] = -[C]` and `[Z(B)] = 0`.
#check CatLib.Witt.vec_zero
#check CatLib.Witt.tensor_class
#check CatLib.Witt.reverse_class
#check CatLib.Witt.center_zero
#check CatLib.Witt.classOf_surjective

-- The center decomposition gives `[C] = [C_A⁰]`.
#check CatLib.Witt.Model.condensationProduct
#check CatLib.Witt.condensation

-- `C ≃ Z(B)` for some fusion category `B` iff `C` has a Lagrangian algebra.
-- A Lagrangian algebra in `C ⊠ Dʳᵉᵛ` gives `[C] = [D]`.
#check CatLib.Witt.IsCenter
#check CatLib.Witt.isCenter_iff_hasLagrangian
#check CatLib.Witt.zero_of_lagrangian
#check CatLib.Witt.class_eq_of_lagrangian_product

-- Proper condensation lowers `⌊FPdim(C)⌋₊`. Every class has a representative
-- in which the only connected étale algebra up to isomorphism is `𝟙`.
#check CatLib.IsCompletelyAnisotropic
#check CatLib.LocalModules.four_mul_globalFPDim_le
#check CatLib.Witt.wellFounded_condensation
#check CatLib.Witt.exists_anisotropic_reduction
#check CatLib.Witt.exists_anisotropic
