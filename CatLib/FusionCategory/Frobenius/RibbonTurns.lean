/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:54:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordAssociator
public import CatLib.FusionCategory.Frobenius.CrossingPeriod
public import CatLib.TensorCategory.Ribbon.ScalarChannels

/-! # Channel scalars and periods for a double crossing -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open FusionCenter Alexander
variable (r : RibbonStructure C)

theorem scalar (A : C) [Simple A] :
    ∃ z : ℂˣ, r.θ.hom.app A = z.val • 𝟙 A := by
  obtain ⟨z,h⟩ := endomorphism_simple_eq_smul_id ℂ (show A ⟶ A from r.θ.hom.app A)
  change z • 𝟙 A = r.θ.hom.app A at h
  have ne : z ≠ 0 := by
    intro e
    rw [e,zero_smul] at h
    have v := r.θ.hom_inv_id_app A
    erw [← h,Limits.zero_comp] at v
    exact id_nonzero A v.symm
  exact ⟨Units.mk0 z ne,h.symm⟩

include r in
theorem inverse_channel (A B D : C) [Simple A] [Simple B] [Simple D] :
    ∃ u : ℂ, ∀ i : D ⟶ A ⊗ B, i ≫ (turn A B).inv = u • i := by
  obtain ⟨a,h⟩ := scalar r A
  obtain ⟨b,k⟩ := scalar r B
  obtain ⟨d,e⟩ := scalar r D
  let t := d / (a*b)
  refine ⟨t.inv,fun i => ?_⟩
  have j : i ≫ (turn A B).hom = t.val • i :=
    r.toBraidingTwist.channel_of_scalars h k e i
  apply (cancel_mono (turn A B).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,j,smul_smul,t.inv_val,one_smul]

def tensorAut (A B : C) : (Aut A × Aut B) →* Aut (A ⊗ B) where
  toFun g := .of (g.1.asIso ⊗ᵢ g.2.asIso)
  map_one' := Aut.ext (Iso.ext (id_tensorHom_id A B))
  map_mul' _ _ := Aut.ext (Iso.ext (tensorHom_comp_tensorHom _ _ _ _).symm)

variable [Fintype (SimpleClass C)]

theorem turn_period (A B : C) :
    (Aut.of (turn A B)) ^ ribbonTwistLevel r = 1 := by
  let t := (twist r A,twist r B)
  have d : t ^ ribbonTwistLevel r = 1 := Prod.ext (twist_level r A) (twist_level r B)
  have e : twist r (A ⊗ B) = tensorAut A B t * Aut.of (turn A B) :=
    Aut.ext (Iso.ext (r.tensor A B))
  have h : Commute (tensorAut A B t) (Aut.of (turn A B)) :=
    Aut.ext (Iso.ext (natural_turn (r.θ.hom.app A) (r.θ.hom.app B)))
  have b := twist_level r (A ⊗ B)
  rwa [e,h.mul_pow,← map_pow,d,map_one,one_mul] at b

theorem fst_period (A B D : C) :
    fst A B D ^ ribbonTwistLevel r = 1 := by
  change (tensorRight D).mapAut _ (Aut.of (turn A B)) ^ _ = _
  rw [← map_pow,turn_period,map_one]

theorem snd_period (A B D : C) : snd A B D ^ ribbonTwistLevel r = 1 := by
  let k := (Aut.autMulEquivOfIso (α_ A B D).symm).toMonoidHom.comp ((tensorLeft A).mapAut (B ⊗ D))
  change k (Aut.of (turn B D)) ^ _ = _
  rw [← map_pow,turn_period,map_one]

variable (s : System C κ) (A B D : C)

omit [Fintype (SimpleClass C)] in
theorem fst_inverse :
    (s.op A B D first⁻¹).asHom = (turn A B).inv ▷ D := by
  rw [first,← map_inv,s.discrete,letters,MonoidHom.comp_apply,map_inv,pairHom_first]
  rfl

omit [Fintype (SimpleClass C)] in
theorem snd_inverse :
    (s.op A B D second⁻¹).asHom = (α_ A B D).hom ≫ A ◁ (turn B D).inv ≫ (α_ A B D).inv := by
  rw [second,← map_inv,s.discrete,letters,MonoidHom.comp_apply,map_inv,pairHom_second]
  exact Category.assoc _ _ _

theorem first_period : s.op A B D (first ^ ribbonTwistLevel r) = 1 := by
  rw [first,← map_pow,s.discrete,letters,MonoidHom.comp_apply,map_pow,pairHom_first,fst_period,map_one]

theorem second_period : s.op A B D (second ^ ribbonTwistLevel r) = 1 := by
  rw [second,← map_pow,s.discrete,letters,MonoidHom.comp_apply,map_pow,pairHom_second,snd_period,map_one]

end Cable


end CatLib.Frobenius.Growth
