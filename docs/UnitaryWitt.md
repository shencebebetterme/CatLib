# Unitarizability and Witt classes over ℂ

The [ordinary](../results/Witt.lean) and [super-Witt](../results/SuperWitt.lean) readers collect the main statements. The [worked examples](../Tests/UnitaryWitt.lean) combine them with explicit functors, algebras and embeddings.

## A category and its class

A [Hilbert presentation](../CatLib/Models/GradedHilbert/UnitaryModel.lean) of a fusion category `C` consists of a tensor structure on finite-dimensional Hilbert spaces graded by finitely many labels, together with a complex-linear tensor equivalence to `C`. The tensor preserves the dagger and the associator and unitors are unitary. Such a presentation implies pseudo-unitarity.

[Witt.unitarizableSubgroup](../CatLib/FusionCategory/Witt/UnitarySubgroup.lean) consists of classes with **some** unitary representative. Equivalently, some representative has a Hilbert presentation. It lies in `Signature.unitary`, the subgroup defined by pseudo-unitarity. To test membership on a given nondegenerate category, choose a maximal connected étale algebra and pass to its [local modules](../CatLib/FusionCategory/Witt/UnitaryCondensation.lean). Each test now applies directly to this completely anisotropic representative. The same method works for [slightly degenerate categories](../CatLib/FusionCategory/SuperWitt/UnitaryCondensation.lean).

## Transport and Morita equivalence

* [Connected étale condensation](../CatLib/FusionCategory/Unitarity/CondensationHilbert.lean) preserves Hilbert presentations for right modules and local modules in any complex braided fusion category. The algebra need not come with a dagger. [Q-system normalization](../CatLib/TensorCategory/Condensation/SchurNormalization.lean) supplies compatible data.
* A [dominant tensor functor with a unit crossing](../CatLib/FusionCategory/Unitarity/CentralImage.lean) carries unitarizability to the target. With dominance dropped it gives the result on the image. Two [fully faithful braided functors](../CatLib/FusionCategory/Unitarity/CentralizingPair.lean) whose images centralize each other and generate the target detect unitarizability jointly. Their images may overlap.
* [UnitaryModel.center_iff](../CatLib/FusionCategory/Unitarity/Morita.lean) detects unitarizability on the Drinfeld center. It gives invariance under braided equivalence of centers and under categorical Morita equivalence.

For two categories admitting Hilbert presentations, equality of Witt classes is equivalent to complementary embeddings of the first category and the reverse of the second in a common [center of a unitary fusion category](../CatLib/FusionCategory/Witt/UnitaryCenter.lean). The [relative version](../CatLib/FusionCategory/SuperWitt/UnitaryProduct.lean) uses a unitary fusion category over sVec.

## From ordinary classes to super-Witt classes

[Base change](../CatLib/FusionCategory/SuperWitt/UnitarySubgroup.lean) is surjective on unitarizable classes. Its kernel is the Ising subgroup restricted to this domain. Membership is detected after base change, both for unitarizability and for [pseudo-unitarity](../CatLib/FusionCategory/SuperWitt/PseudoUnitary.lean). Hence one maximal condensation of a slightly degenerate category tests every ordinary lift.

[Testing the s-simple factors](../CatLib/FusionCategory/SuperWitt/Simple/UnitaryFactors.lean) of the resulting local category suffices. Equality of the two subgroups in either Witt group is equivalent to unitarizability of every pseudo-unitary, completely anisotropic s-simple category. The stronger question for **all** pseudo-unitary fusion categories [reduces to the zero class](../CatLib/FusionCategory/SuperWitt/UnitaryReduction.lean), where the test concerns each given representative. Both statements are reductions of the questions.

## Marked extensions

For each [algebraic minimal extension](../CatLib/FusionCategory/ModularExtension/Minimal/HilbertLift.lean), a unitary lift preserving its marking exists exactly when its target has a Hilbert presentation. The lift is unique up to equivalence over the base. If the base is slightly degenerate, [its own Hilbert presentation](../CatLib/FusionCategory/Fermionic/HilbertExtension.lean) is equivalent to unitarizability of the target. See the [fermionic reader](../papers/P20160330_BruillardEtAl_Fermionic/README.md) for the distinction between these marked lifts and unitary inclusions.
