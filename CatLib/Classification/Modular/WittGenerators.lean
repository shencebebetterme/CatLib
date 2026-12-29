/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:15 +08:00
-/
module

public import CatLib.Classification.Modular.WittGeneratorLabels
public import CatLib.Classification.Modular.AdjointSU2
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
public import CatLib.Classification.RankTwo.FibonacciRule

/-! # Generators for the subgroup of low-rank modular Witt classes

Every nontrivial modular factorization in ranks at most five has two
factors of rank two. For the prime categories, the only additional
nonpointed rules beyond Ising and the adjoint families are the level-four
SU(2) models, which condense to pointed rank three.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt LowRankPointed PrimeModularRule Signature.Pointed WZW.Generation
local notation "p₂" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X : Witt.Model ℂ}

private theorem even_label (i : Fin 4)
    (h : FusionTable.Relabels (categoryRule ℂ X.C) (SlTwo.evenTable (Witt.Adjoint.level i.val))) :
    ∃ z, classOf X = classOf ((Witt.Adjoint.two i.val).model z) := by
  obtain ⟨e,t⟩ := h.exists_categoryTable
  exact ⟨_,SlTwo.EvenWitt.class_eq (X:=X) (ℓ:=Witt.Adjoint.level i.val)
    (by unfold Witt.Adjoint.level;omega) (by unfold Witt.Adjoint.level;omega) e t⟩

private theorem even_generator (i : Fin 4)
    (h : FusionTable.Relabels (categoryRule ℂ X.C) (SlTwo.evenTable (Witt.Adjoint.level i.val))) :
    ∃ a, GeneratorLabel.value a = classOf X := by
  obtain ⟨z,hz⟩ := even_label (X:=X) i h
  obtain ⟨a,e⟩ := FreeLabel.of_two i z
  exact ⟨.inr (.inl a),e.trans hz.symm⟩

private theorem fibonacci_label (r : Nat.card (SimpleClass X.C) = 2)
    (p : ¬ IsPointedTensorCategory (C:=X.C)) :
    ∃ a, FibLetter.value a = classOf X := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci r).mp p
  have t : FusionTable.Relabels (categoryRule ℂ X.C) (SlTwo.evenTable 3) := by
    apply FusionTable.relabels_iff_exists_categoryTable.mpr
    refine ⟨N.label,N.table.trans ?_⟩
    funext i j k
    exact (by decide : ∀ i j k, RankTwo.table 1 i j k = SlTwo.evenTable 3 i j k) i j k
  obtain ⟨z,hz⟩ := even_label (X:=X) 0 t
  rw [hz]
  exact FibLetter.of_root z

theorem two_labels (r : Nat.card (SimpleClass X.C) = 2) :
    (∃ a, FibLetter.value a = classOf X) ∨
      ∃ b, oriented b (primeLine p₂).val = classOf X := by
  by_cases p : IsPointedTensorCategory (C:=X.C)
  · exact .inr (FiniteLabel.of_two ⟨X,rfl,p,by rw [X.pointed_iff_nat_card.mp p,r]⟩)
  exact .inl (fibonacci_label (X:=X) r p)

private theorem prime_generator {r : RibbonStructure X.C} (p : r.IsPrimeModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass X.C)) (hi : Nat.card (SimpleClass X.C) ≤ 5) :
    ∃ a, GeneratorLabel.value a = classOf X := by
  let := SimpleClass.fintype ℂ X.C
  by_cases pt : IsPointedTensorCategory (C:=X.C)
  · obtain ⟨a,h⟩ := FiniteLabel.of_pointed (X:=X) pt lo hi
    exact ⟨.inl a,h⟩
  obtain ⟨⟨a,_⟩,h⟩ := prime_entry lo hi p rfl
  cases a with
  | cyclicTwo => exact (pt (Shape.cyclicTwo.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicThree => exact (pt (Shape.cyclicThree.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicFour => exact (pt (Shape.cyclicFour.groupOfSimples h).choose_spec.isPointed).elim
  | kleinFour => exact (pt (Shape.kleinFour.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicFive => exact (pt (Shape.cyclicFive.groupOfSimples h).choose_spec.isPointed).elim
  | fibonacci =>
    obtain ⟨z,e⟩ := fibonacci_label (X:=X) ((Nat.card_congr h.choose).trans (Nat.card_fin 2)) pt
    exact ⟨.inr (.inl (.inl (.inl ⟨0,FibLetter.pairs z.1⟩,z.2))),e⟩
  | ising =>
    obtain ⟨d,_⟩ := Ising.marking_iff.mp
      ((categorification_iff_relabels ℂ (RankThree.table_laws .ising)).mpr h)
    obtain ⟨a,e⟩ := FiniteLabel.of_ising (Witt.ising_of_four (X:=X) d)
    exact ⟨.inl a,e⟩
  | adjointFive => exact even_generator (X:=X) 1 (h.trans adjointFive_even)
  | adjointSeven => exact even_generator (X:=X) 2 (h.trans adjointSeven_even)
  | adjointNine => exact even_generator (X:=X) 3 (h.trans adjointNine_even)
  | adjointThreeFour =>
    obtain ⟨e,w⟩ := h.exists_categoryTable
    rw [AdjointThreeFour.WittFamily.class_eq (X:=X) (e:=e) w r]
    obtain ⟨a,t⟩ := FreeLabel.of_three ⟨_,AdjointThreeFour.primitive w r⟩
    exact ⟨.inr (.inl a),t⟩
  | suTwoFour =>
    obtain ⟨e,w⟩ := (h.trans suTwoFour_labels).exists_categoryTable
    have z : classOf X = Three.value (SlTwo.LevelFour.reductionIndex e w) :=
      (NondegenerateBraidedFusion.wittClass_model X).symm.trans
        (SlTwo.LevelFour.wittClass_eq e w p.1)
    rw [z]
    obtain ⟨b,t⟩ := FiniteLabel.of_label (Three.label (SlTwo.LevelFour.reductionIndex e w))
    exact ⟨.inl b,t⟩

/-- A proper modular factorization gives a product of two nondegenerate
rank-two Witt models, without any choice of label for the factors. -/
theorem product_of_nonprime {r : RibbonStructure X.C} (p : ¬ r.IsPrimeModular ℂ)
    (hi : Nat.card (SimpleClass X.C) ≤ 5) :
    ∃ A B : Witt.Model ℂ, Nat.card (SimpleClass A.C) = 2 ∧
      Nat.card (SimpleClass B.C) = 2 ∧ Nonempty (Witt.Product A B X) := by
  let := SimpleClass.fintype ℂ X.C
  by_contra bad
  apply p
  refine ⟨r.isModular_of_isMugerNondegenerate ℂ X.nd,fun S hs => ?_⟩
  by_contra! pr
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  obtain ⟨two,_,four⟩ := S.rank_factors_small hs pr.1 pr.2 hi
  let A := ofCategory ℂ S.Category ((r.pullback S.property.ι).isMugerNondegenerate_of_isModular ℂ hs)
  let i : LinearBraidedEmbedding ℂ A.C X.C := ⟨S.property.ι,S.property.fullyFaithfulι⟩
  let B := complementModel A X i
  let q := complementProduct A X i
  apply bad
  refine ⟨A,B,two,?_,⟨q⟩⟩
  have yr := Nat.card_congr q.simplePairs.1
  rw [Nat.card_prod,show Nat.card (SimpleClass A.C) = 2 from two,four] at yr
  change 2 * Nat.card (SimpleClass B.C) = 4 at yr
  omega

theorem model_generator (r : RibbonStructure X.C)
    (lo : 2 ≤ Nat.card (SimpleClass X.C)) (hi : Nat.card (SimpleClass X.C) ≤ 5) :
    ∃ a, GeneratorLabel.value a = classOf X := by
  by_cases p : r.IsPrimeModular ℂ
  · exact prime_generator (X:=X) p lo hi
  obtain ⟨A,B,a,b,⟨q⟩⟩ := product_of_nonprime (X:=X) p hi
  rw [← q.add]
  rcases two_labels (X:=A) a with ⟨i,e⟩|⟨i,e⟩ <;>
    rcases two_labels (X:=B) b with ⟨j,f⟩|⟨j,f⟩ <;> rw [← e,← f]
  · exact GeneratorLabel.pair i j
  · exact ⟨.inr (.inr (i,j)),rfl⟩
  · exact ⟨.inr (.inr (j,i)),add_comm _ _⟩
  have line (d : Bool) : Presents (oriented d (primeLine p₂).val) 2 := by
    cases d
    · exact primeLine_presents p₂
    exact (primeLine_presents p₂).neg
  obtain ⟨u,h⟩ := FiniteLabel.of_ising (ising_of_pointed_four ((line i).add (line j)))
  exact ⟨.inl u,h⟩

theorem generator_exists (l : WittLabel) : ∃ a, GeneratorLabel.value a = l.value := by
  obtain ⟨X,e⟩ := WittModels.realize (l:=2) le_rfl l
  rw [← e]
  let M : Witt.Model ℂ :=
    RibbonStructure.IsModular.nondegenerateModel (r:=X.2.twist) X.2.modular.modular
  rw [show X.witt = classOf M from NondegenerateBraidedFusion.wittClass_model M]
  exact model_generator (X:=M) X.2.twist (X.1.property.1.trans X.2.rank_eq.ge)
    (X.2.rank_eq.le.trans X.1.property.2)

theorem wittLabel_finite : Finite WittLabel :=
  (Nat.card_pos_iff.mp (WittLabel.card.symm ▸ (by decide : 0 < 70))).2

/-- Switch from the classification by anisotropic representatives to
explicit expressions in independent Witt generators. -/
def generatorEquiv : WittLabel ≃ GeneratorLabel := by
  let := freeIndex_finite
  let := wittLabel_finite
  let := Fintype.ofFinite GeneratorLabel
  let := Fintype.ofFinite WittLabel
  let f (a : WittLabel) := (generator_exists a).choose
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · intro i j h
    exact WittLabel.value_injective ((generator_exists i).choose_spec.symm.trans
      ((congrArg GeneratorLabel.value h).trans (generator_exists j).choose_spec))
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,WittLabel.card,GeneratorLabel.card]

@[simp] theorem generatorEquiv_value (i : WittLabel) :
    (generatorEquiv i).value = i.value := (generator_exists i).choose_spec

theorem GeneratorLabel.value_injective : Function.Injective value := by
  intro i j h
  obtain ⟨a,rfl⟩ := generatorEquiv.surjective i
  obtain ⟨b,rfl⟩ := generatorEquiv.surjective j
  rw [generatorEquiv_value,generatorEquiv_value] at h
  rw [WittLabel.value_injective h]

/-- Every expression has a modular realization in ranks two through five. -/
theorem GeneratorLabel.realize (i : GeneratorLabel) : ∃ X : WittModels 2, X.witt = i.value := by
  obtain ⟨a,rfl⟩ := generatorEquiv.surjective i
  rw [generatorEquiv_value]
  exact WittModels.realize le_rfl a

theorem GeneratorLabel.mem_wittSubgroup (i : GeneratorLabel) : i.value ∈ wittSubgroup :=
  AddSubgroup.subset_closure ⟨generatorEquiv.symm i,by
    rw [← generatorEquiv_value,Equiv.apply_symm_apply]⟩

theorem unique_generator {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! i : GeneratorLabel, i.value = m.wittClass := by
  obtain ⟨i,h⟩ := m.exists_wittLabel hi
  exact ⟨generatorEquiv i,(generatorEquiv_value i).trans h,
    fun j e => GeneratorLabel.value_injective (e.trans (h.symm.trans (generatorEquiv_value i).symm))⟩

theorem freePart_le_wittSubgroup : freePart ≤ wittSubgroup :=
  iSup_le fun i => AddSubgroup.zmultiples_le.mpr
    (GeneratorLabel.mem_wittSubgroup (.inr (.inl (.inl (i,false)))))

/-- Exactly sixteen independent infinite cycles together with the
two-primary, three-primary and five-primary finite factors. -/
theorem wittSubgroup_eq : wittSubgroup = freePart ⊔ finitePart := by
  refine le_antisymm ?_ (sup_le freePart_le_wittSubgroup finitePart_le_wittSubgroup)
  rw [wittSubgroup,AddSubgroup.closure_le]
  rintro _ ⟨l,rfl⟩
  obtain ⟨a,e⟩ := generator_exists l
  rw [← e]
  exact GeneratorLabel.mem a

end CatLib.LowRankModular
