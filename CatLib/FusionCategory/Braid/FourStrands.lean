/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Vector construction adapted from quantum-topology 4934c65,
Lemmas/BraidRep/TemperleyLieb.lean.
-/
module

public import CatLib.FusionCategory.Braid.FourStrandTrace

/-!
# Infinite braid image at a primitive tenth root

Place a cap and cup at the right-hand end of CatLib's left-associated
tensor powers. The Temperley–Lieb relations follow from the same two
cup vectors used on three strands.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Kauffman
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] (V : C) [ExactPairing V V]

/-- A cap followed by a cup on the rightmost pair of strands. -/
def lastPair (Y : C) : (Y ⊗ V) ⊗ V ⟶ (Y ⊗ V) ⊗ V :=
  (α_ Y V V).hom ≫ Y ◁ (ε_ V V ≫ η_ V V) ≫ (α_ Y V V).inv

@[reassoc]
theorem lastPair_naturality {Y Z : C} (f : Y ⟶ Z) :
    (f ▷ V) ▷ V ≫ lastPair V Z = lastPair V Y ≫ (f ▷ V) ▷ V := by
  unfold lastPair
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp only [Category.assoc]

theorem lastPair_triple :
    lastPair V V ≫ (ε_ V V ≫ η_ V V) ▷ V ≫ lastPair V V = lastPair V V := by
  let cap := (α_ V V V).hom ≫ V ◁ ε_ V V ≫ (ρ_ V).hom
  have fac : lastPair V V = cap ≫ cupRight V := by
    simp [cap, cupRight, lastPair, MonoidalCategory.whiskerLeft_comp]
  rw [fac,Category.assoc, ← Category.assoc (cupRight V), cupRight_comp_cupCap,
    ← Category.assoc (cupLeft V),cupLeft_comp_capRight,Category.id_comp]

theorem lastPair_adjacent (Y : C) :
    lastPair V (Y ⊗ V) ≫ (lastPair V Y) ▷ V ≫ lastPair V (Y ⊗ V) =
      lastPair V (Y ⊗ V) := by
  let a := (α_ Y V V).hom ▷ V ≫ (α_ Y (V ⊗ V) V).hom
  let b := (α_ Y (V ⊗ V) V).inv ≫ (α_ Y V V).inv ▷ V
  have h := congrArg (fun f => a ≫ Y ◁ f ≫ b) (lastPair_triple V)
  simp only [a,b,lastPair,MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight] at h ⊢
  convert h using 1 <;> monoidal

variable {V} {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem lastPair_sq {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (Y : C) :
    lastPair V Y ≫ lastPair V Y = δ • lastPair V Y := by
  simp only [lastPair,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← Category.assoc (η_ V V),
    hloop, Linear.smul_comp,Category.id_comp,Linear.comp_smul,
    MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]

/-- The three cap-cup generators of the four-strand image, numbered
from the right as for `ArtinBraid.crossing`. -/
def fourPair (X : C) [ExactPairing X X] : Fin 3 → (tensorPower X 4 ⟶ tensorPower X 4) :=
  ![lastPair X (tensorPower X 2), (lastPair X (tensorPower X 1)) ▷ X,
      ((lastPair X (𝟙_ C)) ▷ X) ▷ X]

theorem fourPair_sq {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (i : Fin 3) :
    fourPair V i ≫ fourPair V i = δ • fourPair V i := by
  fin_cases i
  · exact lastPair_sq hloop _
  · change lastPair V (tensorPower V 1) ▷ V ≫ lastPair V (tensorPower V 1) ▷ V =
      δ • (lastPair V (tensorPower V 1) ▷ V)
    rw [← MonoidalCategory.comp_whiskerRight, lastPair_sq hloop, MonoidalLinear.smul_whiskerRight]
  · change ((lastPair V (𝟙_ C)) ▷ V) ▷ V ≫ ((lastPair V (𝟙_ C)) ▷ V) ▷ V =
      δ • (((lastPair V (𝟙_ C)) ▷ V) ▷ V)
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
      lastPair_sq hloop, MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight]

omit [Preadditive C] in
theorem fourPair_comm (X : C) [ExactPairing X X] :
    fourPair X 0 ≫ fourPair X 2 = fourPair X 2 ≫ fourPair X 0 :=
  (lastPair_naturality X (lastPair X (𝟙_ C))).symm

omit [Preadditive C] in
theorem fourPair_middle (X : C) [ExactPairing X X] :
    fourPair X 1 ≫ fourPair X 2 ≫ fourPair X 1 = fourPair X 1 := by
  have h := congrArg (fun f => f ▷ X) (lastPair_adjacent X (𝟙_ C))
  simp only [MonoidalCategory.comp_whiskerRight] at h
  exact h

/-- A vector killed by the farthest cap, together with its successive
translates by the two neighbouring cap-cup generators. -/
def fourVec (X : C) [ExactPairing X X] (δ : k) :
    Fin 3 → (tensorPower X 4 ⟶ tensorPower X 4) :=
  let f := (𝟙 _ - δ⁻¹ • fourPair X 2) ≫ fourPair X 0
  ![f,f ≫ fourPair X 1,(f ≫ fourPair X 1) ≫ fourPair X 2]

theorem fourVec_action {δ : k} (hδ : δ ≠ 0) (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (i b : Fin 3) :
    fourVec V δ b ≫ fourPair V i = ∑ a, tlMat δ i a b • fourVec V δ a := by
  have h010 : fourPair V 0 ≫ fourPair V 1 ≫ fourPair V 0 = fourPair V 0 :=
    lastPair_adjacent V (tensorPower V 1)
  let p := 𝟙 _ - δ⁻¹ • fourPair V 2
  have hp : p ≫ fourPair V 2 = 0 := by
    unfold p
    rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, fourPair_sq hloop, smul_smul,
      inv_mul_cancel₀ hδ, one_smul, sub_self]
  have h02 : (p ≫ fourPair V 0) ≫ fourPair V 2 = 0 := by
    rw [Category.assoc,fourPair_comm,← Category.assoc,hp,Limits.zero_comp]
  refine apply_eq_sum_tlMat (fourVec V δ) (fun i f => f ≫ fourPair V i) δ
    ?_ rfl h02 ?_ ?_ rfl ?_ ?_ ?_ i b
  · change (p ≫ fourPair V 0) ≫ fourPair V 0 = _
    rw [Category.assoc,fourPair_sq hloop,Linear.comp_smul]
    rfl
  · change ((p ≫ fourPair V 0) ≫ fourPair V 1) ≫ fourPair V 0 = _
    rw [Category.assoc, Category.assoc, h010]
    rfl
  · change (fourVec V δ 0 ≫ fourPair V 1) ≫ fourPair V 1 = _
    rw [Category.assoc,fourPair_sq hloop,Linear.comp_smul]
    rfl
  · change ((fourVec V δ 0 ≫ fourPair V 1) ≫ fourPair V 2) ≫ fourPair V 0 = _
    rw [Category.assoc, ← fourPair_comm,← Category.assoc,Category.assoc _ _ (fourPair V 0)]
    change ((p ≫ fourPair V 0) ≫ _ ≫ _) ≫ _ = _
    rw [Category.assoc p _ (fourPair V 1 ≫ _), h010]
    exact h02
  · change ((fourVec V δ 0 ≫ fourPair V 1) ≫ fourPair V 2) ≫ fourPair V 1 = _
    rw [Category.assoc,Category.assoc,fourPair_middle]
    rfl
  · change (fourVec V δ 1 ≫ fourPair V 2) ≫ fourPair V 2 = _
    rw [Category.assoc,fourPair_sq hloop,Linear.comp_smul]
    rfl

/-- The identity of `V ⊗ V` is not a multiple of the cap followed by the cup, when `V` is not
zero and the loop value is not `± 1`. -/
theorem id_add_smul_cupCap_ne_zero {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) (x : k) : 𝟙 (V ⊗ V) + x • (ε_ V V ≫ η_ V V) ≠ 0 := by
  intro h
  have he := Fintype.linearIndependent_iff.mp (independent_cupCap hloop hV hδ)
    ![(1:k), x] (by simpa [Fin.sum_univ_two] using h) 0
  exact one_ne_zero he

/-- Closing the last two strands against their cup and cap. -/
theorem close_lastPair {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    {Y : C} (p : Y ⟶ Y) :
    (((ρ_ Y).inv ≫ Y ◁ η_ V V ≫ (α_ Y V V).inv) ≫
      (p ▷ V) ▷ V ≫ lastPair V Y) ≫ (α_ Y V V).hom ≫ Y ◁ ε_ V V ≫ (ρ_ Y).hom =
      (δ * δ) • p := by
  simp only [lastPair,Category.assoc,Iso.inv_hom_id_assoc]
  rw [associator_naturality_left_assoc,Iso.inv_hom_id_assoc,whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc,hloop,Linear.comp_smul,Category.comp_id, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,smul_smul,MonoidalCategory.whiskerLeft_id]
  simp

theorem fourVec_zero_ne_zero {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ≠ 0) (hδ₁ : δ ^ 2 ≠ 1) : fourVec V δ 0 ≠ 0 := by
  let p := 𝟙 _ + (-δ⁻¹) • lastPair V (𝟙_ C)
  have hp : p ≠ 0 := by
    intro he
    apply id_add_smul_cupCap_ne_zero hloop hV hδ₁ (-δ⁻¹)
    let e := (λ_ (V ⊗ V)).symm ≪≫ (α_ (𝟙_ C) V V).symm
    have h := congrArg (fun g => e.hom ≫ g ≫ e.inv) he
    simpa [p,e,lastPair,Preadditive.add_comp,Preadditive.comp_add,
      Linear.smul_comp,Linear.comp_smul,leftUnitor_naturality] using h
  have close := close_lastPair hloop p
  have h : (p ▷ V) ▷ V ≫ lastPair V ((𝟙_ C ⊗ V) ⊗ V) = fourVec V δ 0 := by
    simp only [p,MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight]
    rw [neg_smul,← sub_eq_add_neg]
    rfl
  intro he
  rw [h,he,Limits.comp_zero,Limits.zero_comp] at close
  exact smul_ne_zero (mul_ne_zero hδ hδ) hp close.symm

variable [BraidedCategory C] {A : k}

theorem lastCrossing_hom_eq (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V))
    (Y : C) : (lastCrossing V Y).hom = A • 𝟙 _ + A⁻¹ • lastPair V Y := by
  simp [lastCrossing,lastPair,hβ,MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul,Preadditive.add_comp,Preadditive.comp_add,
    Linear.smul_comp,Linear.comp_smul]

theorem fourCrossing_hom_eq (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V))
    (i : Fin 3) : (rep V 4 (generator 4 i)).asIso.hom = A • 𝟙 _ + A⁻¹ • fourPair V i := by
  rw [rep, action_generator]
  fin_cases i
  · exact lastCrossing_hom_eq hβ (tensorPower V 2)
  · change (lastCrossing V (tensorPower V 1)).hom ▷ V = _
    rw [lastCrossing_hom_eq hβ,MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight,MonoidalLinear.smul_whiskerRight,id_whiskerRight]
    rfl
  · change ((lastCrossing V (𝟙_ C)).hom ▷ V) ▷ V = _
    simp only [lastCrossing_hom_eq hβ,MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight,id_whiskerRight]
    rfl

theorem fourCrossing_inv_eq (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    (rep V 4 (generator 4 1)⁻¹).asIso.hom = A⁻¹ • 𝟙 _ + A • fourPair V 1 := by
  rw [map_inv,rep,action_generator]
  change (lastCrossing V (tensorPower V 1)).inv ▷ V = _
  have e (Y : C) : (lastCrossing V Y).inv = A⁻¹ • 𝟙 _ + A • lastPair V Y := by
    simp [lastCrossing,lastPair,braiding_inv hA hloop hβ,MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.whiskerLeft_smul,Preadditive.add_comp,Preadditive.comp_add,
      Linear.smul_comp,Linear.comp_smul]
  rw [e,MonoidalPreadditive.add_whiskerRight,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight,id_whiskerRight]
  rfl

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
  {X : D} [ExactPairing X X] {s : ℂ}

/-- At order ten the four-strand image is infinite. The cyclic subgroup
generated by `σ₀ σ₁⁻¹ σ₂` witnesses this already on endomorphisms. -/
theorem not_finite_range_homRep_four (hs : IsPrimitiveRoot (s ^ 4) 10)
    (hloop : η_ X X ≫ ε_ X X = (-(s ^ 2) - s⁻¹ ^ 2) • 𝟙 (𝟙_ D))
    (hβ : (β_ X X).hom = s • 𝟙 (X ⊗ X) + s⁻¹ • (ε_ X X ≫ η_ X X)) (hX : 𝟙 X ≠ 0) :
    ¬ (Set.range (homRep ℂ (tensorPower X 4) X 4)).Finite := by
  intro hf
  obtain ⟨hs0,hδ,hδ₁,-⟩ := loop_ne_of_isPrimitiveRoot hs
  let ρ := homRep ℂ (tensorPower X 4) X 4
  let π : GroupOn 4 →* Module.End ℂ (tensorPower X 4 ⟶ tensorPower X 4) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let u (i : Fin 3) := Linear.rightComp ℂ (tensorPower X 4) (fourPair X i)
  have h₁ (i : Fin 3) : π (generator 4 i) = s • 1 + s⁻¹ • u i := by
    refine LinearMap.ext fun f => ?_
    change homRep ℂ _ X 4 (generator 4 i) f = _
    rw [homRep_apply,fourCrossing_hom_eq hβ,Preadditive.comp_add,Linear.comp_smul,
      Linear.comp_smul,Category.comp_id]
    rfl
  have h₂ : π (generator 4 1)⁻¹ = s⁻¹ • 1 + s • u 1 := by
    refine LinearMap.ext fun f => ?_
    change homRep ℂ _ X 4 (generator 4 1)⁻¹ f = _
    rw [homRep_apply,fourCrossing_inv_eq hs0 hloop hβ,Preadditive.comp_add,Linear.comp_smul,
      Linear.comp_smul,Category.comp_id]
    rfl
  let g := generator 4 0 * (generator 4 1)⁻¹ * generator 4 2
  obtain ⟨n,hn,e⟩ := finite_order_of_finite_image ρ hf g
  have hp : π g ^ n = 1 := by
    rw [← map_pow]
    exact congrArg (fun f => f.toLinearMap) e
  unfold g at hp
  rw [map_mul,map_mul,h₁,h₂,h₁] at hp
  exact pow_ne_one_of_tlMat hs _ (fourVec_zero_ne_zero hloop hX hδ hδ₁) u
    (fourVec_action hδ hloop) hn.ne' hp

end

end CatLib.ArtinBraid.Kauffman
