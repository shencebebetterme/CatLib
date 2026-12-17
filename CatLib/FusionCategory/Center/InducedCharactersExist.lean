/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:14:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Characters from the multiplicity-one lines in the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
open CatLib.CharacterProjector
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- If the Grothendieck ring is commutative, each simple line in the
induced unit gives a character. Distinct lines are separated by the
simple transfer operators, since those operators span the entire
endomorphism algebra and it contains the individual projections. -/
theorem exists_full_character_family (p : PivotalStructure C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) :
    ∃ χ : SimpleClass C → GrothendieckRing C →+* ℂ, ∀ i j, i ≠ j →
      ∃ l : SimpleClass C, χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep) := by
  classical
  obtain ⟨size,mult⟩ := multiplicities p comm
  obtain ⟨n,b,⟨e⟩⟩ := inducedUnit_decomposition_of_multiplicities mult
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let B (j : Fin n) := (b j).1.rep
  let f (j : Fin n) : B j ⟶ U := biproduct.ι B j ≫ e.inv
  let g (j : Fin n) : U ⟶ B j := e.hom ≫ biproduct.π B j
  have fg (i j) : f i ≫ g j = if h : i=j then eqToHom (congrArg B h) else 0 := by
    simp [f,g,biproduct.ι_π]
  have nz (j) : f j ≠ 0 := by
    intro h
    have eq := fg j j
    simp [h] at eq
    exact id_nonzero _ eq.symm
  have line (j) : Module.finrank ℂ (B j ⟶ U) = 1 := by
    simpa [B,U,(b j).property] using mult (b j).1
  let T := transferBasis p
  choose d val using fun (j : Fin n) (i : SimpleClass C) =>
    (finrank_eq_one_iff_of_nonzero' (f j) (nz j)).mp (line j) (f j ≫ T i)
  have one (j) : d j (fusionUnitClass ℂ) = 1 := by
    apply smul_left_injective ℂ (nz j)
    change d j _ • f j = (1 : ℂ) • f j
    rw [val]
    simp [T,transferEnd_unit_rep]
    exact Category.comp_id (f j)
  have prod (j i k) : d j i * d j k = ∑ l, (fusionMultiplicity ℂ i.rep k.rep l.rep : ℂ)*d j l := by
    apply smul_left_injective ℂ (nz j)
    calc
      _ = f j ≫ (T k ≫ T i) := by rw [← Category.assoc,← val,Linear.smul_comp,← val,smul_smul,mul_comm]
      _ = _ := by
        simp only [T,transferBasis_apply,transferEnd_fusion,Preadditive.comp_sum,Preadditive.comp_nsmul]
        have h (l) : f j ≫ transferEnd ℂ p l.rep = d j l • f j := by simpa [T] using (val j l).symm
        simp_rw [h, Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  let u := (Fintype.equivFin (SimpleClass C)).symm
  have extend (j : Fin n) : ∃ ξ : GrothendieckRing C →+* ℂ,
      ∀ i : SimpleClass C, ξ (GrothendieckRing.of i.rep) = d j i := by
    obtain ⟨ξ,hξ⟩ := ModularDimension.character_of_table u (d j ∘ u)
      (by simp [one]) (fun i k => by
        have h := prod j (u i) (u k)
        rw [← u.sum_comp] at h
        exact h)
    exact ⟨ξ,fun i => by simpa using hξ (u.symm i)⟩
  choose χ vals using extend
  have distinct (i j : Fin n) (ne : i ≠ j) : ∃ l, d i l ≠ d j l := by
    by_contra! eq
    let Q := g i ≫ f i
    let z := ∑ l, T.repr Q l*d i l
    have action (k : Fin n) : f k ≫ Q = (∑ l, T.repr Q l*d k l) • f k := by
      conv_lhs => rw [← T.sum_repr Q]
      simp only [Preadditive.comp_sum,Linear.comp_smul,← val,smul_smul,Finset.sum_smul]
    have a : z = 1 := by
      apply smul_left_injective ℂ (nz i)
      change (∑ l, T.repr Q l*d i l) • f i = (1 : ℂ) • f i
      rw [← action]
      simp [Q,← Category.assoc,fg]
    have b' : z = 0 := by
      apply smul_left_injective ℂ (nz j)
      change (∑ l, T.repr Q l*d i l) • f j = (0 : ℂ) • f j
      simp only [eq,← action,Q,← Category.assoc,fg,dite_eq_right ne.symm,zero_comp]
      exact (zero_smul ℂ (f j)).symm
    exact one_ne_zero (a.symm.trans b')
  have card : Fintype.card (SimpleClass C) = Fintype.card (Fin n) := by
    simpa using size.symm.trans (by simpa using (Fintype.card_congr b).symm)
  let v := Fintype.equivOfCardEq card
  refine ⟨χ ∘ v,fun i j ne => ?_⟩
  obtain ⟨l,h⟩ := distinct (v i) (v j) (v.injective.ne ne)
  exact ⟨l,by simpa only [Function.comp_apply,vals] using h⟩

end CatLib.InducedUnit
