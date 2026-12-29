/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:33:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveLabels

/-! # Coherent lifts over a reference Picard frame detect the invariant
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open CategoricalGroup MonoidalSimplex
attribute [local instance] positiveMonoidal
variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] {n : ℕ}
local notation "Δ" => pentagon k C
local notation "Ω" => BrauerPicard.pentagon k C

local notation "S" => products k C

/-- The positive pairing specified by a base triangle. -/
def imagePairing {X Y Z : B} (a : X ⊗ Y ⟶ Z) : Pairing (F.obj X) (F.obj Y) (F.obj Z) :=
  letI := monoidal k C nd
  trianglePairing nd (μ F X Y ≫ F.map a)

/-- Use the original Picard representatives and actual positive products. -/
def positiveFrame : NerveFrame B S where
  obj := F.obj
  product a := imagePairing nd F a

theorem imagePairing_cell {M N P L R X : B} (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X)
    (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d) :
    Nonempty (BrauerPicard.Cell (imagePairing nd F a).val (imagePairing nd F b).val
      (imagePairing nd F c).val (imagePairing nd F d).val) := by
  let := monoidal k C nd
  apply (nonempty_cell_iff_sectorHom nd _ _ _ _).mpr
  simp only [imagePairing,sectorHom_trianglePairing]
  exact map_associative_square F a b c d e

/-- The chosen sector products lift all associative tetrahedra. -/
def positiveFrameSection : (positiveFrame nd F).Section where
  fill a b c d e := (imagePairing_cell nd F a b c d e).some

theorem carries_image {X Y Z : B} (a : X ⊗ Y ⟶ Z) :
    CarriesTriangle nd F a (imagePairing nd F a) (𝟙 _) (𝟙 _) (𝟙 _) := by
  let := monoidal k C nd
  simp only [CarriesTriangle,id_tensorHom_id,Category.comp_id,Category.id_comp,
    imagePairing,sectorHom_trianglePairing]

variable {nd F}

/-- Include a lift over the reference frame into the full labelled nerve. -/
def label (x : (positiveFrame nd F).Lift Δ n) : LabelledSimplex nd F n :=
  ⟨x.1,x.2.val,fun p => eqToHom (congrArg (fun v => v.edge _ _ p) x.2.property.symm),
    fun p q => by
      obtain ⟨x,⟨⟨⟨f,t⟩,h⟩,e⟩⟩ := x
      change f = (positiveFrame nd F).frame x at e
      subst f
      exact carries_image nd F (x.triangle p q)⟩

theorem label_face (x : (positiveFrame nd F).Lift Δ (n+1)) (i : Fin (n+2)) :
    label (x.face i) = (label x).face i := rfl

theorem label_scale (x : (positiveFrame nd F).Lift Δ 3) (z : kˣ) :
    label (x.scale z) = (label x).scale z := rfl

/-- A witness on all sector representatives restricts to every coherent lift
over the reference frame. This determines the base class uniquely. -/
theorem IsFourthKInvariant.eq {κ : FourthCohomology B kˣ}
    (h : IsFourthKInvariant nd F κ) : κ = (positiveFrameSection nd F).κ₄ Δ := by
  obtain ⟨ω,c,u,a,b,e⟩ := h
  apply ((positiveFrameSection nd F).isFourthKInvariant_iff Δ κ).mp
  exact ⟨ω,c,fun y => u (label y),a,fun y => b (label y),fun y z => e (label y) z⟩

end CatLib.PicardModule
