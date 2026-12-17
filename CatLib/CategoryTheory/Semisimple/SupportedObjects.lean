/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:56:06 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import Mathlib.CategoryTheory.Abelian.Subcategory

/-! # Full subcategories supported on a set of simples

The full subcategory on `S ⊆ Irr(M)` consists of the objects with
`Hom(s,m) = 0` for all simples outside `S`. In a finite semisimple
category it is again finite semisimple, with simple classes indexed by `S`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {M : Type*} [Category* M] [Abelian M] (S : Set (SimpleClass M))

/-- A nonzero finite semisimple object has a simple constituent, so `Irr(M)` is inhabited. -/
theorem IsFiniteSemisimple.nonempty_simpleClass {m : M} (ss : IsFiniteSemisimple m)
    (nz : ¬ IsZero m) : Nonempty (SimpleClass M) := by
  by_contra empty
  exact nz ((IsZero.iff_id_eq_zero m).mpr
    (Semisimple.map_ext_simple (𝟭 M) ss (fun i _ => (empty ⟨i⟩).elim)))

/-- An object is supported on `S` if a nonzero map `s → m` from a simple implies `s ∈ S`. -/
def simpleSupport : ObjectProperty M := fun m => ∀ i : SimpleClass M, (∃ f : i.rep ⟶ m, f ≠ 0) → i ∈ S

namespace simpleSupport
local notation "P" => simpleSupport S

instance : (P).IsClosedUnderSubobjects where
  prop_of_mono f _ h i := fun ⟨a,ha⟩ => h i ⟨a ≫ f, fun z => ha ((cancel_mono f).mp (by simpa using z))⟩

instance [∀ i : SimpleClass M, Projective i.rep] : (P).IsClosedUnderQuotients where
  prop_of_epi f _ h i := fun ⟨a,ha⟩ => h i ⟨Projective.factorThru a f,
    fun z => ha (by rw [← Projective.factorThru_comp a f, z, zero_comp])⟩

instance : (P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun _ ⟨_,ha⟩ => False.elim (ha ((isZero_zero _).eq_of_tgt _ _))⟩

instance : (P).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := ⟨by
    rintro m ⟨p⟩ i ⟨f,hf⟩
    by_contra n
    apply hf
    apply p.isLimit.hom_ext
    intro j
    rw [zero_comp]
    by_contra nz
    exact n (p.prop_diag_obj j i ⟨f ≫ p.π.app j,nz⟩)⟩

theorem rep_iff (i : SimpleClass M) : (P) i.rep ↔ i ∈ S := by
  refine ⟨fun h => h i ⟨𝟙 _, id_nonzero _⟩, ?_⟩
  rintro hi j ⟨f,nz⟩
  let := isIso_of_hom_simple nz
  have e : j = i := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  exact e ▸ hi

/-- A simple constituent in any chosen decomposition of a supported object lies in `S`. -/
theorem mem_of_decomposition {m : M} (h : (P) m) {n : ℕ} (v : Fin n → SimpleClass M)
    (e : m ≅ ⨁ fun j => (v j).rep) (j : Fin n) : v j ∈ S := by
  let b := biproduct.ι (fun l => (v l).rep) j
  exact h _ ⟨b ≫ e.inv, fun z => by
    have bz : b = 0 := (cancel_mono e.inv).mp (by simpa using z)
    have t := biproduct.ι_π_self (fun l => (v l).rep) j
    change b ≫ _ = _ at t
    exact id_nonzero _ (t.symm.trans (by rw [bz, zero_comp]))⟩

/-- A simple object in the supported full subcategory is simple in `M`. -/
theorem simple_underlying (m : (P).FullSubcategory) [Simple m] : Simple m.obj := by
  constructor
  intro Y f _
  let Y' : (P).FullSubcategory := ⟨Y, (P).prop_of_mono f m.property⟩
  let f' : Y' ⟶ m := (P).homMk f
  let : (P).ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  let : Mono f' := (P).ι.mono_of_mono_map (show Mono ((P).ι.map f') from inferInstanceAs (Mono f))
  change IsIso ((P).ι.map f') ↔ (P).ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' (P).ι, ne_eq, (P).ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]

variable [∀ i : SimpleClass M, Projective i.rep]

/-- Inclusion identifies the simple classes of the full subcategory with `S`. -/
def simpleEquiv : SimpleClass (P).FullSubcategory ≃ S := by
  let : (P).ι.PreservesMonomorphisms := (P).preservesMonomorphisms_ι_of_isNormalEpiCategory
  let (i : SimpleClass (P).FullSubcategory) : Simple i.rep.obj := simple_underlying S i.rep
  let label (i : SimpleClass (P).FullSubcategory) := SimpleClass.of i.rep.obj
  have mem (i : SimpleClass (P).FullSubcategory) : label i ∈ S :=
    i.rep.property _ ⟨(SimpleClass.repOfIso i.rep.obj).hom, (isIso_iff_nonzero _).mp (by infer_instance)⟩
  apply Equiv.ofBijective (fun i => (⟨label i, mem i⟩ : S))
  constructor
  · intro i j e
    obtain ⟨h⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val e : label i = label j)
    simpa using SimpleClass.of_eq_iff.mpr ⟨(P).isoMk (X := i.rep) (Y := j.rep) h⟩
  · rintro ⟨i,hi⟩
    let T : (P).FullSubcategory := ⟨i.rep, (rep_iff S i).mpr hi⟩
    let : Simple T := @Functor.simple_of_simple_obj _ _ _ _ _ _ (P).ι _ _ _ _ T (inferInstanceAs (Simple i.rep))
    refine ⟨SimpleClass.of T, Subtype.ext ?_⟩
    have e : (SimpleClass.of T).rep.obj ≅ i.rep := (P).ι.mapIso (SimpleClass.repOfIso T)
    exact (SimpleClass.of_eq_iff.mpr ⟨e⟩).trans (SimpleClass.of_rep i)

theorem semisimple (ss : ∀ m : M, IsFiniteSemisimple m) (X : (P).FullSubcategory) : IsFiniteSemisimple X := by
  obtain ⟨n,v,⟨e⟩⟩ := (ss X.obj).exists_rep_decomposition
  let W (j : Fin n) : (P).FullSubcategory :=
    ⟨(v j).rep, (rep_iff S _).mpr (mem_of_decomposition S X.property v e j)⟩
  let : (P).ι.PreservesMonomorphisms := (P).preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨n,W, fun j => @Functor.simple_of_simple_obj _ _ _ _ _ _ (P).ι _ _ _ _ (W j)
    (inferInstanceAs (Simple (v j).rep)), ⟨(P).ι.preimageIso (e ≪≫ ((P).ι.mapBiproduct W).symm)⟩⟩

/-- Finite semisimplicity descends to the subcategory on any subset of the simple labels. -/
theorem finiteAbelian (k : Type*) [Field k] [Linear k M] [FiniteAbelianCategory k M]
    (ss : ∀ m : M, IsFiniteSemisimple m) : FiniteAbelianCategory k (P).FullSubcategory := by
  let := FiniteAbelianCategory.finite_simples (C := M) (k := k)
  let : Finite (SimpleClass (P).FullSubcategory) := Finite.of_equiv _ (simpleEquiv S).symm
  let : LocallyFinite k (P).FullSubcategory := {
    hom_finite _ _ := FiniteDimensional.of_injective ((P).ι.mapLinearMap k) (P).ι.map_injective
    finite_length X := (semisimple S ss X).hasFiniteLength }
  exact FiniteAbelianCategory.ofSemisimple k _ (semisimple S ss)

end simpleSupport
end CatLib
