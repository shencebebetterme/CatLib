/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:47:02 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Supported
public import CatLib.TensorCategory.Ribbon.GeneratorResolution

/-! # Tensor closure by products with generators

For simple representatives in a semisimple category, testing support of
tensoring with a generator suffices if each representative is a retract of
a generator word. This requires neither fusion multiplicities nor braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A resolution between images lifts along a fully faithful additive functor. -/
theorem Resolves.of_fullyFaithful {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] {I : Type*} (V : I → C)
    (X : C) (h : Resolves (F.obj ∘ V) (F.obj X)) : Resolves V X := by
  obtain ⟨n,v,p,q,e⟩ := h
  refine ⟨n,v,fun j => F.preimage (p j),fun j => F.preimage (q j),?_⟩
  apply F.map_injective
  simpa only [F.map_sum, F.map_comp, F.map_preimage, F.map_id] using e

/-- A resolution through supported objects gives support of the object it resolves. -/
theorem Resolves.support {C : Type*} [Category* C] [Abelian C] {I : Type*} {V : I → C}
    {X : C} (r : Resolves V X) {S : Set (SimpleClass C)} (hv : ∀ i, simpleSupport S (V i)) :
    simpleSupport S X := by
  rintro i ⟨f,hf⟩
  obtain ⟨n,v,p,q,eq⟩ := r
  by_contra hn
  have z (j : Fin n) : f ≫ p j = 0 := by
    by_contra ne
    exact hn (hv (v j) i ⟨_,ne⟩)
  apply hf
  rw [← Category.comp_id f, ← eq, Preadditive.comp_sum]
  simp only [← Category.assoc, z, zero_comp, Finset.sum_const_zero]

namespace simpleSupport
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I J : Type*} (f : I ↪ SimpleClass C) (V : I → C) (p : ∀ i, (f i).rep ≅ V i)
  (ss : ∀ X : C, IsFiniteSemisimple X) (G : J → C)
  (step : ∀ j i, simpleSupport (Set.range f) (G j ⊗ V i))
local notation "P" => simpleSupport (Set.range f)

include p ss step in
/-- Support for a generator acting on a simple extends to every supported object. -/
theorem generator_tensor (j : J) {X : C} (hx : (P) X) : (P) (G j ⊗ X) := by
  obtain ⟨n,v,⟨e⟩⟩ := (ss X).exists_rep_decomposition
  apply (P).prop_of_mono (whiskerLeftIso (G j) e ≪≫ leftDistributor _ _).hom
  refine simpleSupport.biproduct _ _ fun i => ?_
  obtain ⟨a,ha⟩ := mem_of_decomposition _ hx v e i
  rw [← ha]
  exact (P).prop_of_mono (whiskerLeftIso (G j) (p a)).hom (step j a)

include p ss step in
/-- Tensoring on the left by a word of generators preserves support. -/
theorem word_tensor (w : List J) {X : C} (hx : (P) X) : (P) (generatorWord G w ⊗ X) := by
  let R (Y : C) := ∀ Z, (P) Z → (P) (Y ⊗ Z)
  have one : R (𝟙_ C) := fun Z hz => (P).prop_of_mono (λ_ Z).hom hz
  suffices ∀ Y, R Y → R (w.foldl (fun A j => A ⊗ G j) Y) from this _ one X hx
  induction w with
  | nil => exact fun _ h => h
  | cons j w ih =>
    intro Y h
    apply ih
    exact fun Z hz => (P).prop_of_mono (α_ Y (G j) Z).hom
      (h _ (generator_tensor f V p ss G step j hz))

include p ss step in
/-- Checking the individual generator products proves tensor closure. -/
theorem tensor_of_generators
    (generate : ∀ i, ∃ w : List J, Nonempty (Retract (V i) (generatorWord G w))) (i l : I) :
    (P) (V i ⊗ V l) := by
  obtain ⟨w,⟨r⟩⟩ := generate i
  let t := r.map (tensorRight (V l))
  exact (P).prop_of_mono t.i (word_tensor f V p ss G step w (range_mem f V p l))

end simpleSupport
end CatLib
