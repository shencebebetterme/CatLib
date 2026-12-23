/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:36:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.PairedSimplicity
public import CatLib.HopfAlgebra.SkewSubalgebra
public import CatLib.HopfAlgebra.ToralRetraction

/-! # The two canonical Hopf subalgebras of a Drinfeld–Jimbo quotient -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} (π : U D →ₐc[k] H) (sign : Bool)
local notation "Γ" => GroupLike k H

local notation "T" => MonoidAlgebra k (Γ)

def X (i : ι) : H := π (direction D (some (i,sign)))

theorem skew (i : ι) : ∃ g h : GroupLike k H, IsSkewPrimitiveElem k g.val h.val (X π sign i) :=
  direction_skew π _ (by simp)

def algebra : Subalgebra k H := SkewSubalgebra.algebra k (X π sign)

local notation "B" => (algebra π sign)

instance hopf : HopfAlgebra k (B) :=
  (SkewSubalgebra.structureOf k (X π sign) (skew π sign)).hopf

def incl : (B) →ₐc[k] H :=
  (SkewSubalgebra.structureOf k (X π sign) (skew π sign)).incl

theorem incl_val (x : B) : incl π sign x = x.val := rfl

theorem inj : Function.Injective (incl π sign) := Subtype.val_injective

def root (i : ι) : B := ⟨_,SkewSubalgebra.root_mem k (X π sign) i⟩

theorem reflect (g : Γ) (x : B) (e : incl π sign x = g.val) : IsGroupLikeElem k x := by
  have hg : IsGroupLikeElem k (incl π sign x) := e.symm ▸ g.isGroupLikeElem_val
  constructor
  · exact (CoalgHomClass.counit_comp_apply (incl π sign) x).symm.trans hg.counit_eq_one
  · apply TensorProduct.map_injective_of_flat_flat (incl π sign).toLinearMap
      (incl π sign).toLinearMap (inj π sign) (inj π sign)
    rw [TensorProduct.map_tmul]
    exact (CoalgHomClass.map_comp_comul_apply (incl π sign) x).trans hg.comul_eq_tmul_self

def group : (Γ) →* GroupLike k (B) where
  toFun g := ⟨⟨_,SkewSubalgebra.torus_mem k (X π sign) g⟩,reflect π sign g _ rfl⟩
  map_one' := GroupLike.val_injective (Subtype.ext rfl)
  map_mul' _ _ := GroupLike.val_injective (Subtype.ext rfl)

def torus : (T) →ₐc[k] (B) :=
  MonoidAlgebra.liftGroupLikeBialgHom.comp (MonoidAlgebra.mapDomainBialgHom k (group π sign))

theorem basis (g : Γ) : torus π sign (MonoidAlgebra.of k (Γ) g) = (group π sign g).val := by
  change MonoidAlgebra.liftGroupLikeBialgHom
    (MonoidAlgebra.mapDomainBialgHom k (group π sign) (MonoidAlgebra.single g 1)) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single]
  exact liftGroupLikeBialgHom_basis k (B) _

theorem toral (t : T) : incl π sign (torus π sign t) = MonoidAlgebra.liftGroupLikeBialgHom t := by
  have e : (incl π sign).toLinearMap ∘ₗ (torus π sign).toLinearMap =
      (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)).toLinearMap := by
    apply (MonoidAlgebra.basis (Γ) k).ext
    intro g
    change incl π sign (torus π sign (MonoidAlgebra.of k (Γ) g)) = _
    rw [basis]
    exact (liftGroupLikeBialgHom_basis k H g).symm
  exact LinearMap.congr_fun e t

theorem torus_injective : Function.Injective (torus π sign) := by
  intro x y h
  apply liftGroupLikeBialgHom_injective k H
  rw [← toral π sign,← toral π sign,h]

theorem generate : Algebra.adjoin k (Set.range (torus π sign ∘ MonoidAlgebra.of k (Γ)) ∪
    Set.range (root π sign)) = ⊤ := by
  apply Subalgebra.map_injective (show Function.Injective (algebra π sign).val from Subtype.val_injective)
  rw [← Algebra.adjoin_image,Algebra.map_top,Set.image_union,← Set.range_comp,← Set.range_comp]
  have h : (algebra π sign).val ∘ (torus π sign ∘ MonoidAlgebra.of k (Γ)) =
      fun g : Γ => g.val := by
    funext g
    rw [Function.comp_apply,Function.comp_apply,basis]; rfl
  rw [h]
  exact (Subalgebra.range_val (algebra π sign)).symm


theorem root_skew (i : ι) : ∃ g h : GroupLike k (B),
    IsSkewPrimitiveElem k g.val h.val (root π sign i) := by
  obtain ⟨a,b,e⟩ := skew π sign i
  refine ⟨group π sign a,group π sign b,?_⟩
  apply IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul
    (group π sign a).isGroupLikeElem_val.counit_eq_one
    (group π sign b).isGroupLikeElem_val.counit_eq_one
  apply TensorProduct.map_injective_of_flat_flat (incl π sign).toLinearMap
    (incl π sign).toLinearMap (inj π sign) (inj π sign)
  rw [map_add,TensorProduct.map_tmul,TensorProduct.map_tmul]
  exact (CoalgHomClass.map_comp_comul_apply (incl π sign) _).trans e.comul_eq_tmul_add_tmul

theorem normal (i : ι) :
    let t := (group π sign (QuantumGroup.toral π i)).val
    t * root π sign i = (if sign then D.w i i else (D.w i i)⁻¹) • (root π sign i * t) := by
  dsimp only
  apply inj π sign
  rw [map_mul,map_smul,map_mul]
  change π (K D i) * π (direction D (some (i,sign))) =
    _ • (π (direction D (some (i,sign))) * π (K D i))
  cases sign
  · simpa only [direction,map_mul,map_smul,Bool.false_eq_true,ite_false] using congrArg π (K_mul_F D i i)
  · simpa only [direction,map_mul,map_smul,ite_true] using congrArg π (K_mul_E D i i)

variable [FiniteDimensional k H]

theorem retract (other : Bool) (hw : ∀ i, D.w i i ≠ 1)
    (e : (B) ≃ₐ[k] WithConv (algebra π other →ₗ[k] k)) :
    ∃ r : (B) →ₐc[k] (T), ∀ t, r (torus π sign t) = t := by
  have : Finite (GroupLike k H) := finite_groupLike k H
  let f := ToralRetraction.restriction (torus π other)
  apply ToralRetraction.split (torus π sign) (root π sign) (generate π sign)
    (root_skew π sign) (f.comp e.toAlgHom)
    ((ToralRetraction.restriction_surj _ (torus_injective π other)).comp e.surjective)
  intro i
  let g := group π sign (QuantumGroup.toral π i)
  have u : IsUnit (e g.val) := IsUnit.map e g.isGroupLikeElem_val.isUnit
  have h := congrArg e (normal π sign i)
  rw [map_mul,map_smul,map_mul] at h
  have ne : (if sign then D.w i i else (D.w i i)⁻¹) ≠ 1 := by
    split
    · exact hw i
    · exact inv_ne_one.mpr (hw i)
  funext a
  exact vanish_of_weight _ _ u ne h
    ⟨_,(MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) a).map (torus π other)⟩

def side (other : Bool) (hw : ∀ i, D.w i i ≠ 1)
    (e : (B) ≃ₐ[k] WithConv (algebra π other →ₗ[k] k)) : Side π sign (B) where
  incl := incl π sign
  inj := inj π sign
  split := ⟨torus π sign,(retract π sign other hw e).choose,(retract π sign other hw e).choose_spec⟩
  toral := toral π sign
  root := root π sign
  simple _ := rfl
  generate := generate π sign

end CatLib.QuantumGroup.Borel.Canonical
