/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:49:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskCrossing
public import CatLib.FusionCategory.Frobenius.DiskPaths

/-! # Pulling a period back to words in a specified order -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]

/-- A word representing a degree in the disk quotient. -/
structure Spelling {I : Type} [Fintype I] (a : Index I) where
  seq : Fin a.1 → I
  degree : content seq = a.2.val

namespace Spelling
variable {a b d e s : Index I} (u : Spelling a) (v : Spelling b) (w : Spelling d)
    (x : Spelling e) (y : Spelling s)
local notation "A" => word F u.seq
local notation "B" => word F v.seq
local notation "D" => word F w.seq
local notation "E" => word F x.seq
local notation "S" => word F y.seq

def chosen (a : Index I) : Spelling a := ⟨letters a,content_letters a⟩

def join : Spelling (merge a b) :=
  ⟨concat u.seq v.seq,by rw [content_concat,u.degree,v.degree]; rfl⟩

def out : A ⟶ part F a := toQuotient F u.seq ≫ toPiece F a.1 a.2.val

instance epi : Epi (out F u) := by
  rcases a with ⟨n,c,hc⟩
  rcases u with ⟨u,hu⟩
  change Fin n → I at u
  change content (n := n) u = c at hu
  subst c
  exact inferInstanceAs (Epi (wordQuotient F u))

theorem out_from : out F u ≫ fromPiece F a.1 a.2.val = toQuotient F u.seq := by
  rcases a with ⟨n,c,hc⟩
  rcases u with ⟨u,hu⟩
  change Fin n → I at u
  change content (n := n) u = c at hu
  subst c
  exact wordQuotient_fromPiece F u

abbrev cat : A ⊗ B ≅ word F (join u v).seq := concatIso F u.seq v.seq

theorem out_multiply : (out F u ⊗ₘ out F v) ≫ multiply F a b =
    (cat F u v).hom ≫ out F (join u v) := by
  rw [multiply,pieceMul,tensorHom_comp_tensorHom_assoc,out_from,out_from,toQuotient_mul_assoc]
  rfl

abbrev four := ((A ⊗ B) ⊗ D) ⊗ E
abbrev five := four F u v w x ⊗ S

def q4 : four F u v w x ⟶ objectFour F a b d e :=
  ((out F u ⊗ₘ out F v) ⊗ₘ out F w) ⊗ₘ out F x

def q5 : five F u v w x y ⟶ objectFive F a b d e s := q4 F u v w x ⊗ₘ out F y

omit [BraidedCategory C] in
private theorem pair_epi {U V X Y : C} (f : U ⟶ V) (g : X ⟶ Y)
    [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  let := FusionCategory.projective ℂ V
  let := FusionCategory.projective ℂ Y
  have : IsSplitEpi (f ⊗ₘ g) :=
    IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 V) f ⊗ₘ Projective.factorThru (𝟙 Y) g,by
      rw [tensorHom_comp_tensorHom,Projective.factorThru_comp,Projective.factorThru_comp,
        id_tensorHom_id]⟩
  infer_instance

attribute [local instance] pair_epi

instance epi4 : Epi (q4 F u v w x) := by
  unfold q4
  infer_instance

instance epi5 : Epi (q5 F u v w x y) := by
  unfold q5
  infer_instance

/-- The covector on the whole invariant space of the word, before taking coinvariants. -/
def pullback (ξ : FieldFour F) (z : 𝟙_ C ⟶ four F u v w x) :=
  ξ a b d e (z ≫ q4 F u v w x)

def cycle : four F u v w x ⟶ four F x u v w :=
  (β_ ((A ⊗ B) ⊗ D) E).hom ≫ (α_ E (A ⊗ B) D).inv ≫ (α_ E A B).inv ▷ D

theorem cycle_shift (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (z : 𝟙_ C ⟶ four F u v w x) :
    shift F a b d e t.toPivotal (z ≫ q4 F u v w x) =
      (z ≫ cycle F u v w x) ≫ q4 F x u v w := by
  rw [shift,rotate_last_free t (twist_part F t ht e)]
  simp only [cycle,q4,Category.assoc,BraidedCategory.braiding_naturality_assoc,
    associator_inv_naturality_assoc,tensorHom_comp_whiskerRight,associator_inv_naturality,
    whiskerRight_comp_tensorHom]

end Spelling
end CatLib.Frobenius.Disk
