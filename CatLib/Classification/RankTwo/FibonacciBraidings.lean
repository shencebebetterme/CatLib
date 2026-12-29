/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:53 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciModels
public import CatLib.FusionCategory.Finiteness.PointedRank
import CatLib.TensorCategory.Center.Averaging.InductionCoend.Properties

/-! # The two actual braidings on a fixed Fibonacci tensor category

Choose the same splitting of the generator square for both braidings.
The hexagon gives the same quadratic for the generator-channel
eigenvalues, so they either agree or are inverse. This decides the
braiding itself on the fixed tensor product, before passing to any
equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe v
variable {C : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C]

/-- The two summands of the generator square jointly detect maps. -/
theorem Split.hom_ext {A X : C} (S : Split A) {f g : A ⊗ A ⟶ X}
    (t : S.tr ≫ f = S.tr ≫ g) (u : S.cup ≫ f = S.cup ≫ g) : f = g := by
  calc
    f = (S.cap ≫ S.cup + S.mul ≫ S.tr) ≫ f := by rw [S.total,Category.id_comp]
    _ = (S.cap ≫ S.cup + S.mul ≫ S.tr) ≫ g := by
      simp only [Preadditive.add_comp,Category.assoc,t,u]
    _ = g := by rw [S.total,Category.id_comp]

namespace Numbering
variable (N : Numbering C)

private theorem on_simples (b c : BraidedCategory C)
    (h : (@BraidedCategory.braiding C _ _ b (N.label 1).rep (N.label 1).rep).hom =
      (@BraidedCategory.braiding C _ _ c (N.label 1).rep (N.label 1).rep).hom)
    (i j : SimpleClass C) :
    (@BraidedCategory.braiding C _ _ b i.rep j.rep).hom = (@BraidedCategory.braiding C _ _ c i.rep j.rep).hom := by
  by_cases hi : i = fusionUnitClass ℂ
  · subst i
    let u := (fusionUnitClassRepIso (C := C) ℂ).symm.hom
    apply (cancel_epi (u ▷ j.rep)).mp
    rw [@braiding_naturality_left C _ _ b, @braiding_naturality_left C _ _ c,
      @braiding_tensorUnit_left C _ _ b, @braiding_tensorUnit_left C _ _ c]
  by_cases hj : j = fusionUnitClass ℂ
  · subst j
    let u := (fusionUnitClassRepIso (C := C) ℂ).symm.hom
    apply (cancel_epi (i.rep ◁ u)).mp
    rw [@braiding_naturality_right C _ _ b, @braiding_naturality_right C _ _ c,
      @braiding_tensorUnit_right C _ _ b, @braiding_tensorUnit_right C _ _ c]
  rw [← N.generator_eq hi, ← N.generator_eq hj]
  exact h

/-- The self-crossing of the generator determines the entire braiding. -/
theorem braiding_ext (b c : BraidedCategory C)
    (h : (@BraidedCategory.braiding C _ _ b (N.label 1).rep (N.label 1).rep).hom =
      (@BraidedCategory.braiding C _ _ c (N.label 1).rep (N.label 1).rep).hom) : b = c := by
  apply braiding_ext_simples ℂ b c
  intro i
  apply CenterInduction.halfBraiding_ext
  intro Y
  change (@BraidedCategory.braiding C _ _ b i.rep Y).hom = (@BraidedCategory.braiding C _ _ c i.rep Y).hom
  apply Semisimple.map_ext_simple (tensorLeft i.rep) (IsMultifusionCategory.semisimple (k := ℂ) Y)
  intro j f
  exact (@braiding_naturality_right C _ _ b _ _ _ f).trans
    (by rw [N.on_simples b c h]; exact (@braiding_naturality_right C _ _ c _ _ _ f).symm)

include N

/-- On the fixed tensor product the only alternative is the reverse braiding. -/
theorem braiding_cases (b c : BraidedCategory C) : c = b ∨ c = @reverseBraiding C _ _ b := by
  obtain ⟨_,d,⟨S⟩⟩ := Split.from_table N.label N.unit N.square
  obtain ⟨D⟩ := S.data d
  obtain ⟨z,hz,r,s⟩ := @Split.MatrixData.eigenvalues C _ _ b _ S D _ d
  obtain ⟨w,hw,t,u⟩ := @Split.MatrixData.eigenvalues C _ _ c _ S D _ d
  rcases reciprocal_roots hw hz with a|a
  · subst w
    exact .inl (N.braiding_ext c b (S.hom_ext (t.trans r.symm) (u.trans s.symm)))
  · right
    apply N.braiding_ext
    let X := (N.label 1).rep
    change (@BraidedCategory.braiding C _ _ c X X).hom = (@BraidedCategory.braiding C _ _ b X X).inv
    apply (cancel_mono (@BraidedCategory.braiding C _ _ b X X).hom).mp
    rw [Iso.inv_hom_id]
    apply S.hom_ext
    · rw [← Category.assoc,t,Linear.smul_comp,r,smul_smul,a,one_smul,Category.comp_id]
    · rw [← Category.assoc,u,Linear.smul_comp,s,smul_smul,← mul_pow,a,one_pow,one_smul,Category.comp_id]

/-- Even after allowing an arbitrary linear tensor autoequivalence, the two
choices cannot be identified. -/
theorem braided_equiv_iff_eq (b c : BraidedCategory C) :
    @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔ b = c := by
  constructor
  · intro h
    rcases N.braiding_cases b c with e|e
    · exact e.symm
    · subst c
      exact False.elim (@not_braided_reverse C _ _ b N.rank N.nonpointed h)
  · rintro rfl
    let := b
    exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C C).mpr ⟨.refl⟩

theorem braiding_ne_reverse (b : BraidedCategory C) : b ≠ @reverseBraiding C _ _ b :=
  fun h => @not_braided_reverse C _ _ b N.rank N.nonpointed ((N.braided_equiv_iff_eq _ _).mpr h)


/-- Transport the braiding of an actual model to the given tensor category. -/
theorem exists_braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨σ,h⟩ := exists_yangLee
  let ρ := σ.toRingEquiv.toRingHom
  let := Conjugate.rigid ρ
  rcases N.tensor_cases ρ h with e|e
  · obtain ⟨F,m,_,_⟩ := e
    exact ⟨BraidedCategory.ofFullyFaithful F⟩
  · obtain ⟨F,m,_,_⟩ := e
    exact ⟨BraidedCategory.ofFullyFaithful F⟩

/-- There are exactly two braidings on this fixed tensor product. -/
theorem card_braidings : Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨b⟩ := N.exists_braiding
  refine Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,N.braiding_ne_reverse b,?_⟩
  exact Set.eq_univ_of_forall fun c => by simpa using N.braiding_cases b c

/-- Forgetting the ribbon leaves exactly the underlying braiding. -/
def ribbonChoicesEquiv (N : Numbering C) : RibbonChoices C ≃ BraidedCategory C where
  toFun := Sigma.fst
  invFun b := letI := b; ⟨b,N.ribbon.some⟩
  left_inv := by
    rintro ⟨b,r⟩
    let := b
    exact congrArg (Sigma.mk b) (N.uniqueRibbon.elim _ r)
  right_inv _ := rfl

theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 2 :=
  (Nat.card_congr N.ribbonChoicesEquiv).trans N.card_braidings

/-- The nontrivial twist of a braiding on the fixed tensor category. -/
def value (N : Numbering C) (b : BraidedCategory C) : ℂ :=
  letI := b
  twistScalar ℂ N.ribbon.some (N.label 1)

theorem value_injective : Function.Injective N.value := by
  intro b c h
  apply (N.braided_equiv_iff_eq b c).mp
  exact (@Numbering.braided_iff C C _ _ b _ _ c N N
    (letI := b; N.ribbon.some) (letI := c; N.ribbon.some)).mpr h

theorem value_spec (b : BraidedCategory C) :
    IsPrimitiveRoot (N.value b) 5 ∧
    TensorCategory.globalDim ℂ C = 2 - (N.value b + (N.value b)⁻¹) := by
  let := b
  exact ⟨N.primitive N.ribbon.some,N.globalDim_of_twist N.ribbon.some⟩

theorem value_reverse (b : BraidedCategory C) :
    N.value (@reverseBraiding C _ _ b) = (N.value b)⁻¹ := by
  let := b
  let r := N.ribbon.some
  let s := r.reverse
  have h := reverseRibbon_twist_over ℂ r (N.label 1)
  let := reverseBraiding C
  exact (congrArg (fun s : RibbonStructure C => twistScalar ℂ s (N.label 1))
    (N.uniqueRibbon.elim N.ribbon.some s)).trans h

/-- Read the invariant from any specified ribbon with the given braiding. -/
theorem value_eq [b : BraidedCategory C] (r : RibbonStructure C) :
    N.value b = twistScalar ℂ r (N.label 1) :=
  congrArg (fun s : RibbonStructure C => twistScalar ℂ s (N.label 1))
    (N.uniqueRibbon.elim N.ribbon.some r)

/-- The twist occurs on the given tensor product exactly when it is a
primitive fifth root with the prescribed intrinsic dimension. -/
theorem value_exists_iff (t : ℂ) :
    (∃ b, N.value b = t) ↔ IsPrimitiveRoot t 5 ∧ TensorCategory.globalDim ℂ C = 2 - (t + t⁻¹) := by
  constructor
  · rintro ⟨b,rfl⟩
    exact N.value_spec b
  · rintro ⟨p,d⟩
    obtain ⟨b⟩ := N.exists_braiding
    obtain ⟨q,h⟩ := N.value_spec b
    have e : t + t⁻¹ = N.value b + (N.value b)⁻¹ := sub_right_inj.mp (d.symm.trans h)
    rcases (add_inv_eq_add_inv_iff (p.ne_zero (by decide)) (q.ne_zero (by decide))).mp e with a|a
    · exact ⟨b,a.symm⟩
    · exact ⟨@reverseBraiding C _ _ b,(N.value_reverse b).trans a.symm⟩

/-- A bijection on structures themselves, before taking equivalence classes. -/
def braidingsEquiv (N : Numbering C) :
    BraidedCategory C ≃ {t : ℂ // IsPrimitiveRoot t 5 ∧ TensorCategory.globalDim ℂ C = 2 - (t + t⁻¹)} :=
  Equiv.ofBijective (fun b => ⟨N.value b,N.value_spec b⟩) (by
    refine ⟨fun _ _ h => N.value_injective (congrArg Subtype.val h),?_⟩
    rintro ⟨t,h⟩
    obtain ⟨b,e⟩ := (N.value_exists_iff t).mpr h
    exact ⟨b,Subtype.ext e⟩)

/-- Each admissible phase determines one braiding, with equality of structures. -/
theorem existsUnique_braiding (t : ℂ) :
    (∃! b, N.value b = t) ↔ IsPrimitiveRoot t 5 ∧ TensorCategory.globalDim ℂ C = 2 - (t + t⁻¹) := by
  rw [← N.value_exists_iff t]
  exact ⟨ExistsUnique.exists,fun ⟨b,e⟩ => ⟨b,e,fun _ h => N.value_injective (h.trans e.symm)⟩⟩

end Numbering

/-- No braiding is assumed on the original category. -/
theorem fixed_structures (rank : Nat.card (SimpleClass C) = 2)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    Nat.card (BraidedCategory C) = 2 ∧ Nat.card (RibbonChoices C) = 2 := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  exact ⟨N.card_braidings,N.card_ribbonChoices⟩

end CatLib.Fibonacci
