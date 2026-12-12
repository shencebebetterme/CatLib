# Witt theory

## Statements and dependencies

Work over an algebraically closed field of characteristic zero. The [Witt reader](results/WittTheory/Witt.lean) and [super-Witt reader](results/WittTheory/SuperWitt.lean) list the checked Lean declarations. Equivalences are linear braided tensor equivalences.

## Ordinary Witt classes

1. The group presentation uses nondegenerate braided fusion categories as generators. Its relations come from braided equivalences, Deligne products and Drinfeld centers. Every class has a representative. The identity is `[Vec]`, the inverse reverses the braiding, and `[Z(B)] = 0`.
2. For connected étale `A`, the center decomposition `Z(C_A) ≃ Cʳᵉᵛ ⊠ C_A⁰` for CatLib's convention on right modules gives `[C] = [C_A⁰]`. In a category admitting a Lagrangian algebra, any connected étale algebra embeds into a Lagrangian algebra. This gives the implication from a Lagrangian algebra in the ambient category to one after condensation.
3. To cancel a center factor, condense its canonical algebra in the product. The resulting local category is the other factor. Testing for Lagrangian algebras after tensoring with arbitrary nondegenerate braided fusion categories then descends through all group relations. The following conditions are equivalent.
   - `[C] = [D]`.
   - `C ⊠ Dʳᵉᵛ` admits a Lagrangian algebra.
   - `C ⊠ Dʳᵉᵛ ≃ Z(B)` for some fusion category `B`.
   - `C ⊠ Z(A) ≃ D ⊠ Z(B)` for some fusion categories `A,B`.

   In particular, Witt triviality, being a center and admitting a Lagrangian algebra are equivalent.
4. Proper condensation strictly decreases `⌊FPdim(C)⌋₊`. Iteration reaches a completely anisotropic category. For two such representatives of one class, the central lifts into a common center give a braided equivalence. Thus the representative is unique up to braided equivalence.
5. Over `ℂ`, a positive ribbon structure gives the phase `ξ(C) = (∑ i, θᵢ dᵢ²) / √(∑ i, dᵢ²)`. Positivity passes to local modules. A fusion category is pseudo-unitary exactly when its center is pseudo-unitary. Combining this with multiplicativity and the Gauss sum of a center gives `ξ(C) = ξ(D)` whenever the classes agree and both ribbons are positive.

## Super-Witt classes

The presentation of `SuperWittGroup k` uses slightly degenerate categories with a specified equivalence of their symmetric center with `sVec`. Its relations use braided equivalences, complementary factors over the common symmetric center and relative centers. Each complementary pair realizes the relative Deligne universal property. The proof identifies the intersection as `sVec` and verifies the balanced multiplication functor. The construction uses product witnesses and does not select a relative product model for every pair.

The unit is `[sVec]`, the inverse is the reverse category, and extension of scalars is a homomorphism `[C] ↦ [C ⊠ sVec]`. A minimal modular extension of `B` maps to `[B]`. In particular a nondegenerate category of dimension four with an embedded `sVec` lies in the kernel.

## Standalone clients

[Condensation](Tests/WittCondensation.lean) · [Lagrangian extension](Tests/WittLagrangianExtension.lean) · [Cancellation and uniqueness](Tests/WittCancellation.lean) · [Central charge](Tests/WittChargeInvariant.lean) · [Relative Deligne products](Tests/RelativeProductJoin.lean) · [Super-Witt group](Tests/SuperWitt.lean) · [Extension of scalars](Tests/SuperWittHom.lean)

## References

- Davydov, Müger, Nikshych and Ostrik, [The Witt group of non-degenerate braided fusion categories](https://arxiv.org/abs/1009.2117).
- Davydov, Nikshych and Ostrik, [On the structure of the Witt group of braided fusion categories](https://arxiv.org/abs/1109.5558).
