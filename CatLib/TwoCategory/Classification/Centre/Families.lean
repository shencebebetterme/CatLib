/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed
public import CatLib.TwoCategory.Condensation.Map
public import CatLib.TwoCategory.Classification.Centre.Monoidal
public import CatLib.CategoryTheory.Semisimple.Representable

@[expose] public section
/-!
# Natural families of 2-morphisms to an endomorphism of a unit

For an endomorphism `b` of a unit and an endomorphism `p` of an object `y`, the 2-morphisms
`p ⊗ x ⟶ y ⊗ x ⊗ b` that are natural in `x` form a space, a functor of `p`.  It is represented if
the endomorphisms of `y` are finite semisimple and the objects `x` are those of a finite semisimple
2-category, for a family is determined by its value at a generator.

## Main results

* `families`: the space of natural families.
* `exists_universal_family`: there is a universal natural family.
-/

universe w u

open CategoryTheory Bicategory CatLib.TwoCategory LinearTwoCat CatLib.HigherCategory.MultifusionClassification.WittBimodule

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k]

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι} (b : D.EndUnit l)

/-- The families of 2-morphisms `p ⊗ x ⟶ y ⊗ x ⊗ b` that are natural in `x`. -/
def families {y : D.hom i j} (p : y ⟶ y) : Submodule k
    (∀ x : D.hom j l, ((D.right x).map y y).obj p ⟶ (D.actLeft (D.tensor y x)).obj b) where
  carrier := {v | ∀ (x x' : D.hom j l) (f : x ⟶ x'),
    LegsComm (D.interchange p f) (D.swapLeft b (((D.left y).map x x').obj f)) (v x) (v x')}
  zero_mem' x x' f := by simp [LegsComm, LocallyAdditive.zero_whiskerRight, LocallyAdditive.whiskerLeft_zero]
  add_mem' hv hw x x' f := by
    have h₁ := hv x x' f
    have h₂ := hw x x' f
    unfold LegsComm at h₁ h₂ ⊢
    simp [CatLib.TwoCategory.LocallyAdditive.add_whiskerRight, CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add, h₁, h₂]
  smul_mem' r v hv x x' f := by
    have h := hv x x' f
    unfold LegsComm at h ⊢
    simp [CatLib.TwoCategory.LocallyLinear.smul_whiskerRight (k := k), CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul (k := k), h]

variable {b}

/-- A natural family precomposed with a 2-morphism. -/
theorem precomp_mem_families {y : D.hom i j} {p q : y ⟶ y} (θ : p ⟶ q)
    {v : ∀ x : D.hom j l, ((D.right x).map y y).obj q ⟶ (D.actLeft (D.tensor y x)).obj b}
    (hv : v ∈ families b q) : (fun x => ((D.right x).map y y).map θ ≫ v x) ∈ families b p :=
  fun x x' f => LegsComm.comp (D.interchange_natural_left θ f) (hv x x' f)

variable (b) in
/-- Precomposition of natural families with 2-morphisms. -/
def precompFamilies {y : D.hom i j} (p q : y ⟶ y) :
    (p ⟶ q) →ₗ[k] families b q →ₗ[k] families b p :=
  have (x : D.hom j l) := ((D.right x).linear y y).1
  have (x : D.hom j l) := ((D.right x).linear y y).2
  LinearMap.mk₂ k (fun θ v => ⟨fun x => ((D.right x).map y y).map θ ≫ v.1 x,
      precomp_mem_families θ v.2⟩)
    (fun θ θ' v => Subtype.ext (funext fun x => by
      simp [Functor.map_add]))
    (fun r θ v => Subtype.ext (funext fun x => by
      simp [Functor.map_smul]))
    (fun θ v v' => Subtype.ext (funext fun x => by simp))
    (fun r θ v => Subtype.ext (funext fun x => by simp))

/-- A natural family through which all others factor uniquely. -/
def IsUniversal {y : D.hom i j} {J : y ⟶ y} (u : families b J) : Prop :=
  ∀ p : y ⟶ y, Function.Bijective fun θ : p ⟶ J => precompFamilies b p J θ u

/-- A natural family is determined by its value at an object of which all objects are retracts. -/
theorem eq_zero_of_generator {R : D.hom j l} (r : ∀ x : D.hom j l, Condensation R x)
    {y : D.hom i j} {p : y ⟶ y}
    {v : ∀ x : D.hom j l, ((D.right x).map y y).obj p ⟶ (D.actLeft (D.tensor y x)).obj b}
    (hv : v ∈ families b p) (h : v R = 0) : v = 0 := by
  funext x
  have h₁ := hv R x (r x).f
  unfold LegsComm at h₁
  rw [h, LocallyAdditive.zero_whiskerRight, Limits.zero_comp] at h₁
  apply ((r x).map (D.left y).toPseudofunctor).whiskerLeft_injective
  rw [Pi.zero_apply]
  exact ((Iso.eq_inv_comp _).2 h₁.symm).trans (by
    rw [Limits.comp_zero]
    exact (LocallyAdditive.whiskerLeft_zero _).symm)

variable (b) in
/-- **There is a universal natural family.** -/
theorem exists_universal_family [IsAlgClosed k] (y : D.hom i j)
    (hy : Linear.IsFiniteSemisimple k (y ⟶ y))
    (h : IsFiniteSemisimpleTwoCategory (D.hom j l).Obj k) :
    ∃ (J : y ⟶ y) (u : families b J), IsUniversal u := by
  obtain ⟨R, hR⟩ := h.exists_forall_retract
  let r x := (hR x).some
  have (p : y ⟶ y) : FiniteDimensional k (families b p) := by
    have := (LocallyFiniteLinear.homFinite (k := k) (D.tensor y R)
      (D.tensor y R)) (((D.right R).map y y).obj p)
      ((D.actLeft (D.tensor y R)).obj b)
    refine FiniteDimensional.of_injective ((LinearMap.proj R).comp (families b p).subtype) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => Subtype.ext (eq_zero_of_generator r v.2 hv)
  refine Linear.IsFiniteSemisimple.exists_representing (fun p : y ⟶ y => families b p) hy (precompFamilies b _ _) ?_ ?_
  · exact fun p v => Subtype.ext (funext fun x => by simp [precompFamilies])
  · exact fun f g v => Subtype.ext (funext fun x => by simp [precompFamilies])

end CatLib.HigherCategory.MultifusionClassification
