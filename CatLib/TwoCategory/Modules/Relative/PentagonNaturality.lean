/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:03:49 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedPentagonNaturality

/-! # The pentagonator is natural in four bimodule functors

The naturality isomorphisms of the two paths around the pentagon are
pasted from those of the associator and the tensor compositors. Equality
of the two resulting isomorphisms follows from density of pure quadruples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}
    {N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C}
    {P P' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {Q Q' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') (K : Q ⟶ Q')

/-- Mark the target by the images of the specified source objects. -/
def markImages {I : Type*} (x : I → M.carrier) :
    MarkedFamily.Arrow (I := I) (A := A) (B := B) (k := k) ⟨M,x⟩
      ⟨M', fun i => F.obj.toFunctor.obj (x i)⟩ :=
  ⟨F,fun _ => Iso.refl _⟩

variable [IsAlgClosed k] [CharZero k]

/-- Tensor two functors using the fixed relative products. -/
abbrev relativeTensorMap : M.relativeProduct N ⟶ M'.relativeProduct N' :=
  tensorMap (M.relativeTensor N) (M'.relativeTensor N') F G

local infixl:85 " ⊡ " => relativeTensorMap

local notation "I" => ((M.carrier × N.carrier) × P.carrier) × Q.carrier
local notation "f" => markImages F (fun i : I => i.1.1.1)
local notation "g" => markImages G (fun i : I => i.1.1.2)
local notation "h" => markImages H (fun i : I => i.1.2)
local notation "l" => markImages K (fun i : I => i.2)

open MarkedFamily in
/-- Naturality of the two-associator route. -/
def pentagonShortNaturality :
    F ⊡ G ⊡ H ⊡ K ≫ M'.pentagonShort N' P' Q' ≅
      M.pentagonShort N P Q ≫ F ⊡ (G ⊡ (H ⊡ K)) :=
  (Cell.pentagonShortNatural (f) (g) (h) (l)).iso

open MarkedFamily in
/-- Naturality of the three-associator route, including the two
interchanges for the outermost tensor factors. -/
def pentagonLongNaturality :
    F ⊡ G ⊡ H ⊡ K ≫ M'.pentagonLong N' P' Q' ≅
      M.pentagonLong N P Q ≫ F ⊡ (G ⊡ (H ⊡ K)) :=
  (Cell.pentagonLongNatural (f) (g) (h) (l)).iso

/-- Paste the pentagonator at the source after short-path naturality. -/
def pentagonatorAtSource :
    F ⊡ G ⊡ H ⊡ K ≫ M'.pentagonShort N' P' Q' ≅
      M.pentagonLong N P Q ≫ F ⊡ (G ⊡ (H ⊡ K)) :=
  pentagonShortNaturality F G H K ≪≫
    whiskerRightIso (M.relativePentagonator N P Q) (F ⊡ (G ⊡ (H ⊡ K)))

/-- Paste the pentagonator at the target before long-path naturality. -/
def pentagonatorAtTarget :
    F ⊡ G ⊡ H ⊡ K ≫ M'.pentagonShort N' P' Q' ≅
      M.pentagonLong N P Q ≫ F ⊡ (G ⊡ (H ⊡ K)) :=
  whiskerLeftIso (F ⊡ G ⊡ H ⊡ K) (M'.relativePentagonator N' P' Q') ≪≫
    pentagonLongNaturality F G H K

open MarkedFamily in
/-- The modification equation for the pentagonator in all four variables. -/
theorem relativePentagonator_naturality :
    pentagonatorAtSource F G H K = pentagonatorAtTarget F G H K :=
  Cell.eq_of_dense (Cell.pentagonAtSource (f) (g) (h) (l))
    (Cell.pentagonAtTarget (f) (g) (h) (l)) (M.four_dense N P Q) (fun _ => rfl)

end CatLib.FiniteSemisimpleBimoduleCategory
