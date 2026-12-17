/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:43:15 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Center.TransferIrreducibles

/-! # Matrix representations of the ordinary and signed sectors

A unital representation by matrices on the simple basis extends to the
cover. The two lifts act by equal matrices in the ordinary sector and by
opposite matrices in the signed sector. Invariant subspaces are preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter RankFour.DualPairCover InducedUnit
attribute [local instance] monoidal abelian coverRigid forgetMonoidal coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Multiplicativity on pairs of basis elements is enough to extend maps
to a possibly noncommutative target ring. -/
theorem representation_of_simple_basis {A : Type*} [Ring A] (d : SimpleClass C → A)
    (unit : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ k, fusionMultiplicity ℂ i.rep j.rep k.rep • d k) :
    ∃ ρ : GrothendieckRing C →+* A, ∀ i, ρ (GrothendieckRing.of i.rep) = d i := by
  let B := simpleBasis (C := C) ℂ
  let L := B.constr ℤ d
  have val (i) : L (GrothendieckRing.of i.rep) = d i := by
    rw [← simpleBasis_apply ℂ i]
    exact B.constr_basis ℤ d i
  have rows (i j) : L (B i * B j) = L (B i) * L (B j) := by
    simp only [B,simpleBasis_apply,val,← GrothendieckRing.of_tensor]
    rw [GrothendieckRing.of_eq_sum_simples ℂ]
    simpa only [map_sum,map_zsmul,map_nsmul,val,natCast_zsmul,fusionMultiplicity] using (prod i j).symm
  have row_mul (i) (b : GrothendieckRing C) : L (B i*b) = L (B i)*L b := by
    conv_lhs => rw [← B.sum_repr b]
    conv_rhs => rw [← B.sum_repr b]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,rows]
  have mult (a b : GrothendieckRing C) : L (a*b) = L a * L b := by
    conv_lhs => rw [← B.sum_repr a]
    conv_rhs => rw [← B.sum_repr a]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,row_mul]
  have one : L 1 = 1 := by
    rw [← GrothendieckRing.of_unit, ← GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), val,unit]
  exact ⟨{ L.toAddMonoidHom with map_one' := one, map_mul' := mult },val⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sign of a lifted label in either sector. -/
def sectorSign (signed b : Bool) : ℂ := if signed && b then -1 else 1

/-- A representation on either multiplication table lifts to the full
Grothendieck ring of the cover. -/
theorem sectorRepresentation_lift (signed : Bool) (d : SimpleClass C → Module.End ℂ V)
    (unit : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l,
      (if signed then signedCoefficient C i j l else (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ)) • d l) :
    ∃ ρ : GrothendieckRing (Cover C) →+* Module.End ℂ V,
      ∀ b i, ρ (GrothendieckRing.of (signedObject C b i)) = sectorSign signed b • d i := by
  classical
  let e := simpleClasses C
  let := Fintype.ofEquiv (Bool × SimpleClass C) e
  let row (z : Bool × SimpleClass C) := sectorSign signed z.1 • d z.2
  let u := fusionUnitClass (C := C) ℂ
  have unitClass : e (false,u) = fusionUnitClass (C := Cover C) ℂ := by
    let z : positive C u ≅ 𝟙_ (Cover C) :=
      SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison (C := C)).hom.naturality _)
    let g := positiveRepIso C u ≪≫ z ≪≫ (fusionUnitClassRepIso (C := Cover C) ℂ).symm
    exact (e (false,u)).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨g⟩).trans (fusionUnitClass (C := Cover C) ℂ).of_rep)
  have coeff (i j l : Bool × SimpleClass C) :
      fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep = signMultiplicity C (i.1 ^^ j.1 ^^ l.1) i.2 j.2 l.2 :=
    (fusionMultiplicity_congr ℂ (signedObjectIso C i.1 i.2) (signedObjectIso C j.1 j.2)
      (signedObjectIso C l.1 l.2)).trans (cover_multiplicity C ..)
  obtain ⟨ρ,val⟩ := representation_of_simple_basis (row ∘ e.symm)
    (by rw [←unitClass]; simp [row,sectorSign,u,unit]) (by
      intro I J
      obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective I
      obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective J
      rw [← e.sum_comp]
      simp only [Function.comp_apply,Equiv.symm_apply_apply,coeff,Fintype.sum_prod_type,Fintype.sum_bool]
      have ordinary (i j l) := signMultiplicity_add C i j l
      cases signed <;> cases a <;> cases b <;>
        simp [row,sectorSign,prod,←ordinary,signedCoefficient,sub_smul,add_smul,
          Finset.sum_sub_distrib,Finset.sum_add_distrib] <;> abel)
  refine ⟨ρ,fun b i => ?_⟩
  rw [← GrothendieckRing.of_iso (signedObjectIso C b i),val]
  simp [row,e]

/-- The cover representation of an irreducible sector representation is
irreducible since its positive labels act by the original matrices. -/
theorem irreducible_lift {signed : Bool} (d : SimpleClass C → Module.End ℂ V)
    (irr : ∀ W : Submodule ℂ V, (∀ i v, v ∈ W → d i v ∈ W) → W=⊥ ∨ W=⊤)
    (ρ : GrothendieckRing (Cover C) →+* Module.End ℂ V)
    (val : ∀ b i, ρ (GrothendieckRing.of (signedObject C b i)) = sectorSign signed b • d i) :
    IsIrreducibleFusionRepresentation ρ := by
  intro W stable
  apply irr W
  intro i v hv
  have h := stable (simpleClasses C (false,i)) v hv
  rwa [GrothendieckRing.of_iso (signedObjectIso C false i),val,
    show sectorSign signed false = 1 by simp [sectorSign],one_smul] at h

end CatLib.IntrinsicSphericalization
