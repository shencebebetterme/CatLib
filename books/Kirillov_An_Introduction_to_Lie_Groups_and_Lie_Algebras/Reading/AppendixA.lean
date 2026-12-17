/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:50:28 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.ClassicalLattices
import CatLib.Modular.WZW.HighestRoot
import CatLib.Modular.WZW.TypeAOrbit
import CatLib.Modular.WZW.TypeBOrbit
import CatLib.Modular.WZW.TypeCOrbit
import CatLib.Modular.WZW.TypeDOrbit
public import CatLib.LieTheory.Semisimple
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Appendix A. Root Systems and Simple Lie Algebras

p. 159. The Euclidean form gives each long root squared length 2. Write Q for the
root lattice, P for the weight lattice, ρ for the half-sum of the positive roots,
θ for a highest root, h = ht(θ)+1 and h∨ = ⟨ρ,θ∨⟩+1.

The coordinate formulas below follow the appendix's numbering, starting at 1.
In the Lean checks coordinates start at 0. The checks give matrix Lie algebras,
coordinate root vectors, and counts of distinct positive roots. The lattice
quotients, identifications of Weyl groups, and Coxeter data are stated alongside them.
-/

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory
open CatLib.WZW

section AppendixA

-- The WZW realization uses coordinates in the simple-root and
-- simple-coroot bases. The marks and comarks are the actual coefficients
-- of θ and θ∨. This identifies the tabulated h∨ with 1 + ht(θ∨).
#check DynkinType.root_highestRoot
#check DynkinType.coroot_highestRoot
#check DynkinType.dualCoxeter
#check DynkinType.dynkinCoordinates

/-! ### §A.1. Aₙ = sl(n+1, ℂ), n ≥ 1 (p. 160) -/

-- The Cartan consists of traceless diagonal matrices. Coordinates eᵢ on their
-- dual satisfy ∑ eᵢ = 0. With representatives of sum zero the form is the dot product.
#check fun n : ℕ ↦ LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ

-- For i ≠ j the line ℂ Eᵢⱼ has root eᵢ−eⱼ, with coroot Eᵢᵢ−Eⱼⱼ.
#check diagonal_lie_matrixUnit
#check LieAlgebra.SpecialLinear.singleSubSingle

-- The positive roots have i < j. Among them eᵢ−eᵢ₊₁ are simple, giving the chain
-- with −1 on both adjacent diagonals and 2 on the diagonal. There are n(n+1)/2 positives.
#check pairWeight (-1)
#check ncard_positiveRootsA
#check CartanMatrix.A

-- Reflection in eᵢ−eⱼ exchanges the two coordinates, in particular for adjacent
-- simple roots. Statement only for the full Weyl group and the remaining data:
-- W = Sₙ₊₁. P consists of tuples integral modulo common translation, and Q of
-- integral, sum-zero representatives. P/Q ≅ ℤ/(n+1). The chamber is x₁>⋯>xₙ₊₁;
-- for P₊ use weak inequalities in P. Here θ=e₁−eₙ₊₁ and ρ=(n,n−1,…,0)
-- modulo common translation. Both Coxeter numbers equal n+1.
#check reflection_difference_coordinates
-- Normalize the final coordinate to zero. The coordinate-sum residue presents P/Q.
#check typeA_coordinateLatticeQuotient
#check ncard_positiveRootsA
-- In Dynkin coordinates the weights of the vector representation sum
-- to zero. The Weyl action on r-subsets realizes each exterior orbit.
#check TypeA.sum_eps
#check TypeA.onLattice_subset
#check TypeA.exteriorEquiv
#check DynkinType.dualCoxeter_A

/-! ### §A.2. Bₙ = so(2n+1, ℂ), n ≥ 1 (pp. 161–162) -/

-- In a basis for the split symmetric form the Cartan has diagonal (x,−x,0).
-- The matrix B interchanges two n-blocks and fixes the remaining coordinate.
-- The printed map a ↦ Ba gives a skew matrix. The Lie algebra isomorphism to a
-- diagonal-form model is conjugation by a change of basis, as in this equivalence.
#check LieAlgebra.Orthogonal.typeB
#check LieAlgebra.Orthogonal.typeBEquivSo'
#check LieAlgebra.Orthogonal.soIndefiniteEquiv

-- With (eᵢ,eⱼ)=δᵢⱼ the roots are ±eᵢ±eⱼ and ±eᵢ. Write Hᵢ=Eᵢᵢ−Eₙ₊ᵢ,ₙ₊ᵢ.
-- For eᵢ−eⱼ the vector is Eᵢⱼ−Eₙ₊ⱼ,ₙ₊ᵢ; for eᵢ+eⱼ it is Eᵢ,ₙ₊ⱼ−Eⱼ,ₙ₊ᵢ.
-- For −eᵢ−eⱼ take Eₙ₊ᵢ,ⱼ−Eₙ₊ⱼ,ᵢ, and for eᵢ take Eᵢ,₂ₙ₊₁−E₂ₙ₊₁,ₙ₊ᵢ;
-- transpose gives a negative short root vector. Long coroots are ±Hᵢ±Hⱼ,
-- short coroots ±2Hᵢ. Positive roots are eᵢ±eⱼ (i<j) and eᵢ, indexed by n² choices.
#check positiveRootBC 1
#check ncard_positiveRootsBC (a := 1)

-- Simple roots are the adjacent differences followed by eₙ. Kirillov places the
-- simple coroot in the row index; Mathlib's root-pairing convention places it in
-- the column, so transpose Mathlib's B to read the printed B matrix.
#check CartanMatrix.B_transpose

-- The last simple reflection flips xₙ and the others exchange neighbors.
-- Statement only for the group identification and the lattice and Coxeter data:
-- signed permutations form W. Q=ℤⁿ; P consists of all-integral or all-half-integral
-- tuples, so P/Q ≅ ℤ/2. The chamber is x₁>⋯>xₙ>0; P₊ is its closure intersected with P.
-- ρ=(n−1/2,…,1/2). For n≥2, θ=e₁+e₂, h=2n and h∨=2n−1. In B₁ the only positive
-- root is e₁, and h=h∨=2 (the e₂ in the displayed highest root requires n≥2).
#check reflection_axial_coordinates
#check reflection_difference_coordinates
-- The short root together with all coordinate differences generates the full integral lattice.
#check typeB_coordinateRootLattice
-- Every Weyl element permutes the signed coordinate weights. The
-- comark computation applies at rank at least two.
#check TypeB.step_permutation
#check DynkinType.dualCoxeter_B

/-! ### §A.3. Cₙ = sp(n, ℂ), n ≥ 1 (p. 163) -/

-- The alternating form has off-diagonal blocks I and −I. The Cartan has diagonal
-- (x,−x); sp(n,ℂ) in this book uses matrices of size 2n.
#check LieAlgebra.Symplectic.sp

-- With (eᵢ,eⱼ)=δᵢⱼ/2, the roots are ±eᵢ±eⱼ and ±2eᵢ. The root vector for eᵢ−eⱼ
-- is as in B; for eᵢ+eⱼ it is Eᵢ,ₙ₊ⱼ+Eⱼ,ₙ₊ᵢ and for −eᵢ−eⱼ its transpose.
-- For ±2eᵢ take Eᵢ,ₙ₊ᵢ and its transpose. The respective coroots are ±Hᵢ±Hⱼ
-- and ±Hᵢ. There are n² positives: eᵢ±eⱼ (i<j) and 2eᵢ.
#check positiveRootBC 2
#check ncard_positiveRootsBC (a := 2)

-- The last simple root is 2eₙ. Transposing the type C matrix gives Kirillov's layout.
#check CartanMatrix.C_transpose

-- Statement only. W acts by all signed permutations with the same chamber as Bₙ.
-- P=ℤⁿ and Q consists of the integral tuples of even sum, so P/Q ≅ ℤ/2.
-- P₊ consists of decreasing (weakly) nonnegative integral tuples.
-- θ=2e₁, ρ=(n,n−1,…,1), h=2n and h∨=n+1.
#check reflection_axial_coordinates
-- Coordinate-sum parity has kernel Q and computes the full index two in C.
#check coordinateRootLattice_eq_ker
#check typeC_coordinateLatticeQuotient
#check ncard_positiveRootsBC
-- In rank at least two the first fundamental orbit consists of all
-- signed coordinate weights. The rank-one case is type A₁.
#check TypeC.step_permutation
#check TypeC.vector_orbit
#check TypeC.vector_mem
#check DynkinType.dualCoxeter_C

/-! ### §A.4. Dₙ = so(2n, ℂ), n ≥ 2 (pp. 164–165) -/

-- Use the split symmetric form with off-diagonal identity blocks; the Cartan has
-- diagonal (x,−x). As in §A.2, the equivalence of Lie algebras uses a basis change.
#check LieAlgebra.Orthogonal.typeD
#check LieAlgebra.Orthogonal.typeDEquivSo'

-- With (eᵢ,eⱼ)=δᵢⱼ the roots are ±eᵢ±eⱼ. Matrix root vectors and coroots are the
-- two-coordinate ones of Bₙ. The n(n−1) positive roots have first sign + and i<j.
-- The fork ends in eₙ₋₁−eₙ and eₙ₋₁+eₙ; for D₂ the two vertices are disconnected.
#check positiveRootD
#check ncard_positiveRootsD
#check CartanMatrix.D_two
#check CartanMatrix.D_three'

-- Statement only. W permutes coordinates and flips an even number of signs.
-- Reflection in eₙ₋₁+eₙ exchanges and negates those coordinates as checked below.
-- P consists of
-- all-integral or all-half-integral tuples; Q consists of integral tuples of even sum.
-- P/Q ≅ (ℤ/2)² for even n and ℤ/4 for odd n. The chamber is x₁>⋯>xₙ₋₁>|xₙ|;
-- for dominant weights impose weak inequalities and membership in P.
-- ρ=(n−1,n−2,…,0), θ=e₁+e₂ and h=h∨=2n−2. For D₂ each A₁ component has a highest root.
#check reflection_sum_coordinates
-- The even-sum root lattice has index two among integral weights; half-integral weights enlarge P.
#check typeD_integralLatticeQuotient
#check ncard_positiveRootsD
-- The action and the comark sum are checked in the irreducible
-- D family of rank at least four. The parity restriction remains.
#check TypeD.step_permutation
#check TypeD.vector_orbit
#check DynkinType.dualCoxeter_D

end AppendixA

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
