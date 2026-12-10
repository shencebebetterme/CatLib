# Witt theory

## Statements and dependencies

Work over an algebraically closed field of characteristic zero. The group law on nondegenerate braided fusion categories is Deligne tensor product. Braided equivalences are linear. This guide records the mathematical targets separately from the declarations that have been checked in Lean.

1. Two categories are Witt equivalent when they become braided equivalent after tensoring each with a Drinfeld center. Equivalently, `C ⊠ Dʳᵉᵛ` is a Drinfeld center. Proving the equivalence of descriptions requires cancellation of centers. The identity is the class of vector spaces and the inverse reverses the braiding.
2. The canonical algebra of a center is Lagrangian. For connected étale `A`, the center factorization `Z(C_A) ≃ C ⊠ (C_A⁰)ʳᵉᵛ` yields `[C] = [C_A⁰]`. In the Lagrangian case `C_A⁰ ≃ Vec`. The converse to Witt triviality uses the characterization by a single center.
3. A category is completely anisotropic if every connected étale algebra is isomorphic to the unit as an algebra. Maximal condensation gives an anisotropic representative. Its uniqueness up to braided equivalence requires the description of connected étale algebras in a product of anisotropic categories.
4. For a pseudo-unitary category over the complex numbers with canonical positive ribbon structure, `ξ(C) = (∑ i, θᵢ dᵢ²) / √(∑ i, dᵢ²)`. Multiplicativity and the center Gauss sum give a Witt invariant on pseudo-unitary classes. The ribbon and positivity assumptions matter for the sign of the normalization.
5. The super-Witt group uses slightly degenerate categories with specified symmetric center `sVec`, relative tensor product over `sVec`, and relative centers. The standard map from the ordinary Witt group tensors with `sVec`.

## References

- Davydov, Müger, Nikshych and Ostrik, [The Witt group of non-degenerate braided fusion categories](https://arxiv.org/abs/1009.2117).
- Davydov, Nikshych and Ostrik, [On the structure of the Witt group of braided fusion categories](https://arxiv.org/abs/1109.5558).
