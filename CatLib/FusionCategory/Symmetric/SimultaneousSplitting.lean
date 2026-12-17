/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:42:56 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.SuperSplitting
public import CatLib.CategoryTheory.Monoidal.SuperDecomposition

/-! # Simultaneous super trivialization of a finite family

Once a decomposition has been obtained, any further extension retains
it. The construction therefore applies to every finite family of objects
annihilated by Schur functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SplittingTarget
open TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {L : C.obj} (line : OddLine L) [HasRightDual L]
    {ι : Type*} (X : ι → C.obj) [∀ i, HasRightDual (X i)] (d : ι → ℕ)
    (h : ∀ i, HasRelation k (X i) (d i))

include line h

theorem split_finset (s : Finset ι) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D), ∀ i ∈ s,
      ∃ (m : ℕ) (P : OrthogonalLines (e.F.obj (X i)) m),
        m < d i ∧ P.IsSuper (e.F.obj L) ∧ P.total = 𝟙 _ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C,identity C,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨D,e,split⟩ := ih
    let : HasRightDual (e.F.obj L) :=
      { rightDual := e.F.obj (Lᘁ), exact := mapExactPairing e.F L (Lᘁ) }
    let : HasRightDual (e.F.obj (X i)) :=
      { rightDual := e.F.obj ((X i)ᘁ), exact := mapExactPairing e.F (X i) ((X i)ᘁ) }
    obtain ⟨E,f,m,P,hm,parity,total⟩ :=
      split_of_relation (C := D) (line.map e.F) ((h i).map e.F)
    refine ⟨E,e.comp f,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact ⟨m,P,hm,parity,total⟩
    obtain ⟨r,Q,hr,q,t⟩ := split j hjs
    exact ⟨r,Q.map f.F,hr,q.map f.F,Q.map_total f.F t⟩

/-- A single braided linear left adjoint makes every member of the
finite family a direct sum of copies of the even and odd lines. -/
theorem split_finite [Finite ι] :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D), ∀ i,
      ∃ (m : ℕ) (parity : Fin m → Bool), m < d i ∧
        Nonempty (e.F.obj (X i) ≅ ⨁ fun j => if parity j then e.F.obj L else 𝟙_ D.obj) := by
  let := Fintype.ofFinite ι
  obtain ⟨D,e,split⟩ := split_finset (C := C) line X d h Finset.univ
  refine ⟨D,e,fun i => ?_⟩
  obtain ⟨m,P,hm,q,t⟩ := split i (Finset.mem_univ _)
  obtain ⟨parity,r⟩ := P.super_decomposition q t
  exact ⟨m,parity,hm,r⟩

end SplittingTarget
end CatLib
