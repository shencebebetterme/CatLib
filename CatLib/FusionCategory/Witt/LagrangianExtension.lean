/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:13:19 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ComponentPresentation
public import CatLib.FusionCategory.Witt.Lagrangian
public import CatLib.FusionCategory.Center.FullCenterLagrangian
public import CatLib.FusionCategory.Center.UnderlyingEtaleModules
public import CatLib.FusionCategory.Dimension.LagrangianExtension
public import CatLib.FusionCategory.EtaleExtensions

/-! # Extending connected étale algebras to Lagrangian algebras

In `Z(C)` the central action of a connected étale algebra `A` restricts
to an indecomposable component of `C_{U(A)}`. Reconstruct this component
as `C_B`. The restriction yields an algebra embedding `A ↪ Z(B)`, and
the full center `Z(B)` is Lagrangian.

Thus in a nondegenerate category admitting a Lagrangian algebra, every
connected étale algebra lies in a Lagrangian one. Equivalently the existence
of a Lagrangian algebra passes to and from local modules. See Davydov,
Müger, Nikshych and Ostrik, *The Witt group of non-degenerate braided
fusion categories*, §§3–5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter MonObj
open scoped CategoryTheory.Obj
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C]

attribute [local instance] FusionCategory.center

/-- Restrict the central action of `A` to a simple orbit in `C_{U(A)}`. Its full
center supplies a Lagrangian extension of `A` inside `Z(C)`. -/
theorem IsConnectedEtaleAlgebraObject.exists_fullCenter_extension
    (A : Mon (Center C)) (h : IsConnectedEtaleAlgebraObject k A.X) :
    ∃ B : Mon C, IsLagrangianAlgebra k (FullCenter.ofFusion k B.X).obj ∧
      Nonempty (A ⟶ Mon.mk (FullCenter.ofFusion k B.X).obj) := by
  let := h.1.1
  let : FiniteAbelianCategory k (RightModules ((Center.forget C).obj A.X)) :=
    RightModules.finiteAbelian k ((Center.forget C).mapMon.obj A)
  obtain ⟨ss,⟨s⟩⟩ := h.underlying_modules
  obtain ⟨B,F,full,faithful,nz,sem,irr,_⟩ :=
    simpleActionOrbit.exists_algebraEmbedding (C := C) k ss s
  let P := FullCenter.ofFusion k B.X
  exact ⟨B, P.lagrangian k sem irr, ⟨Mon.Hom.mk (P.restrictHom A.X F.toFunctor)⟩⟩

end

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include h nd in
/-- The algebra underlying a local algebra `L` is Lagrangian exactly when
`L` is Lagrangian in `C_A⁰`, since the two squared dimensions differ by
the factor `FPdim(A)²`. -/
theorem LocalModules.ambientAlgebra_lagrangian_iff :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    ∀ L : CommMon (LocalModules A),
      IsLagrangianAlgebra k ((ambientAlgebra A).obj L).X ↔ IsLagrangianAlgebra k L.X := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  intro L
  have conn : IsConnectedEtaleAlgebraObject k ((ambientAlgebra A).obj L).X ↔
      IsConnectedEtaleAlgebraObject k L.X := ambientAlgebra_connectedEtale_iff k A h.1.2 L
  have dim : fusionFPDim k ((ambientAlgebra A).obj L).X =
      fusionFPDim k A * fusionFPDim k L.X := fpDim_carrier k A h L.X
  rw [IsLagrangianAlgebra, IsLagrangianAlgebra, conn, dim, globalFPDim k A h nd,
    eq_div_iff (pow_ne_zero 2 (fpDim_pos_of_connectedEtale k h).ne'), mul_pow, mul_comm]
end

namespace Witt
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}

/-- In a category admitting a Lagrangian algebra, every connected étale
algebra `A` has a Lagrangian extension `A ⟶ L`. -/
theorem HasLagrangian.exists_extension (h : HasLagrangian X) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    ∃ L : Mon X.C, IsLagrangianAlgebra k L.X ∧ Nonempty (Mon.mk A ⟶ L) := by
  obtain ⟨B,c,b,⟨E⟩⟩ := (isCenter_iff_hasLagrangian X).mpr h
  let := FusionCategory.center k B
  let F := E.equiv.functor
  let D := F.mapMon.obj (Mon.mk A)
  have hd : IsConnectedEtaleAlgebraObject k D.X := ha.map F E.equiv.fullyFaithfulFunctor
  obtain ⟨T,ht,⟨f⟩⟩ := hd.exists_fullCenter_extension D
  obtain ⟨L,hl,⟨i⟩⟩ := IsLagrangianAlgebra.exists_preimage
    (B := Mon.mk (FullCenter.ofFusion k T.X).obj) E.equiv ht
  let := E.equiv.inverseMonoidal
  exact ⟨L,hl,⟨E.equiv.mapMon.functor.preimage (f ≫ i.hom)⟩⟩

/-- The extension map is a split monomorphism on the actual carriers. -/
theorem HasLagrangian.exists_embedding (h : HasLagrangian X) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    ∃ (L : Mon X.C) (f : Mon.mk A ⟶ L), IsLagrangianAlgebra k L.X ∧ IsSplitMono f.hom := by
  obtain ⟨L,hl,⟨f⟩⟩ := h.exists_extension A ha
  exact ⟨L,f,hl,ha.splitMono f.hom hl.1.not_isZero⟩

/-- Condensing any connected étale `A` in a category admitting a Lagrangian
algebra gives a category of local modules admitting a Lagrangian algebra. -/
theorem HasLagrangian.condense (h : HasLagrangian X) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    HasLagrangian (X.condense A ha) := by
  obtain ⟨L,hl,⟨f⟩⟩ := h.exists_extension A ha
  let := ha.1.1
  let := hl.1.1.1
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let u : A ⟶ L.X := f.hom
  let : IsMonHom u := f.isMonHom_hom
  exact ⟨(LocalModules.fromExtension u).toMon,
    (LocalModules.fromExtension_lagrangian_iff k u ha hl.1 X.nd).mpr hl⟩

/-- The existence of a Lagrangian algebra is invariant under arbitrary
connected étale condensation `X ↦ X_A⁰`. -/
theorem hasLagrangian_condense_iff (X : Model k) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    HasLagrangian (X.condense A ha) ↔ HasLagrangian X := by
  refine ⟨?_, fun h => h.condense A ha⟩
  let := ha.1.1
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  rintro ⟨L,hl⟩
  let : IsCommMonObj L.X := hl.1.1.1
  let D : CommMon (LocalModules A) := CommMon.mk L.X
  exact ⟨((LocalModules.ambientAlgebra A).obj D).toMon,
    (LocalModules.ambientAlgebra_lagrangian_iff k A ha X.nd D).mpr hl⟩

/-- A nondegenerate braided fusion category is a center if and only if its
local modules over a specified connected étale algebra form a center. -/
theorem isCenter_condense_iff (X : Model k) (A : X.C) [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    IsCenter (X.condense A ha) ↔ IsCenter X := by
  rw [isCenter_iff_hasLagrangian, isCenter_iff_hasLagrangian, hasLagrangian_condense_iff]

/-- Along any finite sequence of connected étale condensations, the two
categories either both have a Lagrangian algebra or neither does. -/
theorem Reduces.hasLagrangian_iff {Y : Model k} (r : Reduces X Y) :
    HasLagrangian Y ↔ HasLagrangian X := by
  induction r with
  | refl => exact Iff.rfl
  | tail _ s ih =>
    cases s with
    | condense A ha _ => exact (hasLagrangian_condense_iff _ A ha).trans ih

/-- Being a Drinfeld center is invariant under any finite condensation sequence. -/
theorem Reduces.isCenter_iff {Y : Model k} (r : Reduces X Y) :
    IsCenter Y ↔ IsCenter X :=
  (isCenter_iff_hasLagrangian Y).trans
    (r.hasLagrangian_iff.trans (isCenter_iff_hasLagrangian X).symm)

end Witt
end CatLib
