/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:18:27 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedAssociativity
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # Grothendieck characters of the signed spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C)
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

/-- Tensoring by the negative unit exchanges the two lifts of a simple. -/
def signTensor (b : Bool) (i : SimpleClass C) :
    signObject sd ⊗ signedObject sd b i ≅ signedObject sd (!b) i := by
  cases b
  · exact signObject_tensor sd _
  · exact signObject_tensor sd _ ≪≫ oppositeTwice sd _

omit [Fintype (SimpleClass C)] in
/-- The cover table counts the positive or negative channel according to the
product of the three signs, including signs on the tensor factors. -/
theorem signed_multiplicity (a b c : Bool) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (signedObject sd a i) (signedObject sd b j) (signedObject sd c l) =
      signMultiplicity sd (a ^^ b ^^ c) i j l := by
  let X := signedObject sd
  let N (a b c : Bool) (i j l : SimpleClass C) := fusionMultiplicity ℂ (X a i) (X b j) (X c l)
  let S := signObject sd
  let : ExactPairing S S := exactPairingCongrRight (cover_selfDual sd S).some
  let simple (b : Bool) (r : SimpleClass C) : Simple (X b r) := Simple.of_iso (signedObjectIso sd b r).symm
  have left (a b c : Bool) (i j l : SimpleClass C) : N (!a) b c i j l = N a b (!c) i j l := by
    let eq : X (!a) i ⊗ X b j ≅ S ⊗ (X a i ⊗ X b j) :=
      whiskerRightIso (signTensor sd a i).symm (X b j) ≪≫ α_ S (X a i) (X b j)
    exact ((Linear.homCongr ℂ (Iso.refl (X c l)) eq).finrank_eq.trans
      (tensorLeftHomLinearEquiv ℂ (X c l) S S (X a i ⊗ X b j)).symm.finrank_eq).trans
      (Linear.homCongr ℂ (signTensor sd c l) (Iso.refl _)).finrank_eq
  have swap (a b c : Bool) (i j l : SimpleClass C) : N a b c i j l = N b a c j i l :=
    (fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd (X a i)).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (cover_selfDual sd (X c l)).some).trans
       (fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd (X b j)).some))
  have right (b c : Bool) : N false (!b) c i j l = N false b (!c) i j l :=
    (swap _ _ _ _ _ _).trans ((left _ _ _ _ _ _).trans (swap _ _ _ _ _ _))
  have base (c : Bool) : N false false c i j l = signMultiplicity sd c i j l := signedOutput sd c i j l
  change N a b c i j l = _
  cases a <;> cases b <;> cases c <;> first
    | exact base _
    | exact (right false _).trans (base _)
    | exact (left false _ _ i j l).trans (base _)
    | exact (left false _ _ i j l).trans ((right false _).trans (base _))

omit [Fintype (SimpleClass C)] in
theorem signed_multiplicity_rep (a b c : Bool) (i j l : SimpleClass C) :
    fusionMultiplicity ℂ ((simpleClasses sd (a,i)).rep) ((simpleClasses sd (b,j)).rep)
      ((simpleClasses sd (c,l)).rep) = signMultiplicity sd (a ^^ b ^^ c) i j l :=
  (fusionMultiplicity_congr ℂ (signedObjectIso sd a i) (signedObjectIso sd b j) (signedObjectIso sd c l)).trans
    (signed_multiplicity sd a b c i j l)

/-- Extend a signed or an unsigned character through the cover. Its values on
opposite lifts differ by the prescribed parity of the sign object. -/
theorem exists_cover_character (odd : Bool) (v : SimpleClass C → ℂ) (unit : v (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, v i * v j = ∑ l, ((signMultiplicity sd false i j l : ℂ) +
      (if odd then -1 else 1) * signMultiplicity sd true i j l) * v l) :
    ∃ χ : GrothendieckRing (Cover sd) →+* ℂ, ∀ b i,
      χ (GrothendieckRing.of (simpleClasses sd (b,i)).rep) = (if odd && b then -1 else 1) * v i := by
  classical
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let L := simpleClasses sd
  let eval (i : Bool × SimpleClass C) : ℂ := (if odd && i.1 then -1 else 1) * v i.2
  have hm (i j : Bool × SimpleClass C) : eval i * eval j = ∑ l : Bool × SimpleClass C,
      (fusionMultiplicity ℂ (L i).rep (L j).rep (L l).rep : ℂ) * eval l := by
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
    simp only [eval,L,signed_multiplicity_rep]
    cases odd <;> cases a <;> cases b <;> simp only [Bool.xor_false,Bool.xor_true,Bool.false_and,Bool.true_and,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul,mul_neg,neg_neg] at prod ⊢ <;> rw [prod] <;>
      (try rw [← Finset.sum_neg_distrib]) <;> apply Finset.sum_congr rfl <;> intro l _ <;> ring
  let E := (Fintype.equivFin (Bool × SimpleClass C)).symm
  let num := E.trans L
  have eu : L (false,fusionUnitClass ℂ) = fusionUnitClass ℂ := by
    have iso := signedObjectIso sd false (fusionUnitClass ℂ) ≪≫ positiveUnitIso sd
    let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
    change (simpleClasses sd) (false,fusionUnitClass ℂ) = SimpleClass.of (𝟙_ (Cover sd))
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  have h0 : eval (E (num.symm (fusionUnitClass ℂ))) ≠ 0 := by
    rw [← eu]
    simp [num,eval,unit]
  obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table num (fun i => eval (E i)) h0 (fun i j =>
    (hm (E i) (E j)).trans (E.sum_comp _).symm)
  refine ⟨χ,fun b i => ?_⟩
  simpa [num,eval] using hχ (E.symm (b,i))

end CatLib.SelfDualSphericalization

