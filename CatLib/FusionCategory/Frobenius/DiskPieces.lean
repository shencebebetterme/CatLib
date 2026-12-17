/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:34:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndCovector

/-! # Four- and five-slot decomposition of the invariant chains -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair


section
variable {I H : Type} {X Y : Ind C}

structure Expansion (I : Type) (X : Ind C) where
  obj : I → C
  inc : ∀ i, (Ind.yoneda (C := C)).obj (obj i) ⟶ X
  joint : Joint inc
  assembly : Assembly inc

def Expansion.tensor (x : Expansion I X) (y : Expansion H Y) :
    Expansion (I × H) (X ⊗ Y) where
  obj p := x.obj p.1 ⊗ y.obj p.2
  inc p := P (x.inc p.1) (y.inc p.2)
  joint := Joint.pairing x.joint y.joint
  assembly := Assembly.pairing x.assembly y.assembly

end

def parts : Expansion (Index I) T := ⟨part F,inclusion F,joint_parts F,assembly F⟩

abbrev two := (parts F).tensor (parts F)
abbrev three := (two F).tensor (parts F)
abbrev four := (three F).tensor (parts F)
abbrev five := (four F).tensor (parts F)

variable (a b d e s : Index I)

abbrev objectFour := ((part F a ⊗ part F b) ⊗ part F d) ⊗ part F e
abbrev objectFive := objectFour F a b d e ⊗ part F s

abbrev alongFour : (J).obj (objectFour F a b d e) ⟶ ((T ⊗ T) ⊗ T) ⊗ T :=
  P (P (P (inclusion F a) (inclusion F b)) (inclusion F d)) (inclusion F e)

abbrev alongFive : (J).obj (objectFive F a b d e s) ⟶ (((T ⊗ T) ⊗ T) ⊗ T) ⊗ T :=
  P (alongFour F a b d e) (inclusion F s)

abbrev putFour (v : 𝟙_ C ⟶ objectFour F a b d e) : Hochschild.ChainsThree T :=
  (J).map v ≫ alongFour F a b d e

abbrev putFive (v : 𝟙_ C ⟶ objectFive F a b d e s) : Hochschild.ChainsFour T :=
  (J).map v ≫ alongFive F a b d e s

abbrev FieldFour := ∀ a b d e : Index I, Module.Dual ℂ (𝟙_ C ⟶ objectFour F a b d e)

theorem testFour (ξ : Module.Dual ℂ (Hochschild.ChainsThree T))
    (h : ∀ a b d e v, ξ (putFour F a b d e v) = 0) : ξ = 0 := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact test (four F).joint ξ
    (fun (((a,b),d),e) v => h a b d e v)

theorem testFive (ξ : Module.Dual ℂ (Hochschild.ChainsFour T))
    (h : ∀ a b d e s v, ξ (putFive F a b d e s v) = 0) : ξ = 0 := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact test (five F).joint ξ
    (fun ((((a,b),d),e),s) v => h a b d e s v)

/-- A covector on each finite four-slot summand specifies exactly one
functional on the full chain space. -/
theorem assembleFour (u : FieldFour F) :
    ∃! ξ : Module.Dual ℂ (Hochschild.ChainsThree T),
      ∀ a b d e v, ξ (putFour F a b d e v) = u a b d e v := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨ξ,hξ⟩ := Assembly.covector (four F).assembly (S := 𝟙_ C)
    (fun (((a,b),d),e) => u a b d e)
  refine ⟨ξ,fun a b d e v => hξ (((a,b),d),e) v,?_⟩
  intro η hη
  apply sub_eq_zero.mp
  apply testFour F
  intro a b d e v
  exact sub_eq_zero.mpr ((hη a b d e v).trans (hξ (((a,b),d),e) v).symm)

theorem inclusion_scale (i : I) :
    inclusion F a ≫ scale F i = (2 : ℂ) ^ a.2.val i • inclusion F a := by
  rcases a with ⟨n,c⟩
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp c.property
  have eq : (⟨n,c⟩ : Index I) = ⟨n,⟨content v,
      Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩⟩ :=
    congrArg (Sigma.mk n) (Subtype.ext hv.symm)
  rw [eq]
  change pieceSlot F n (content v) ≫ scale F i =
    (2 : ℂ) ^ content v i • pieceSlot F n (content v)
  let q := wordQuotient F v
  let := FusionCategory.projective ℂ (piece F n (content v))
  let s := Projective.factorThru (𝟙 _) q
  have es : s ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
  have es' : pieceSlot F n (content v) = (J).map s ≫ slot F v := by
    rw [slot_factor,← Functor.map_comp_assoc,es,CategoryTheory.Functor.map_id,Category.id_comp]
  rw [es',Category.assoc,slot_scale,Linear.comp_smul]

end CatLib.Frobenius.Disk
