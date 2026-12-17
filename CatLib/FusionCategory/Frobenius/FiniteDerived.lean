/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:17:52 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Finite generation of derived functors with a scalar action

One equivariant term in a projective resolution suffices for finiteness
in that degree. The joint image of the cycles in that term and in the
derived functor is a submodule, even without choosing scalars on cycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory ProjectiveResolution HomologicalComplex
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [HasProjectiveResolutions C]

theorem leftDerived_additive {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive where
  map_add {X Y} f g := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h : (lift f P Q + lift g P Q).f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ (f + g) := by
      rw [HomologicalComplex.add_f_apply, Preadditive.add_comp, lift_commutes_zero,
        lift_commutes_zero, Preadditive.comp_add]
    rw [← cancel_mono (Q.isoLeftDerivedObj F n).hom,
      isoLeftDerivedObj_hom_naturality (f + g) P Q _ h,
      Preadditive.add_comp, isoLeftDerivedObj_hom_naturality f P Q _ (lift_commutes_zero f P Q),
      isoLeftDerivedObj_hom_naturality g P Q _ (lift_commutes_zero g P Q),
      Functor.map_add, Preadditive.comp_add]

variable (R : Type*) [CommRing R] [IsNoetherianRing R] {k : Type*} [Field k]

/-- An equivariant subquotient of a finite module is finite. -/
theorem finite_subquotient {A V W : ModuleCat.{0} k} [Module R V] [Module R W]
    (i : A ⟶ V) (q : A ⟶ W) [Mono i] [Epi q]
    (lift : ∀ (r : R) (x : A), ∃ y : A, i y = r • i x ∧ q y = r • q x)
    [Module.Finite R V] : Module.Finite R W := by
  let L : Submodule R (V × W) := {
    carrier := Set.range fun x : A => (i x, q x)
    zero_mem' := ⟨0, Prod.ext (map_zero i.hom) (map_zero q.hom)⟩
    add_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, Prod.ext (map_add i.hom x y) (map_add q.hom x y)⟩
    smul_mem' := by
      rintro r _ ⟨x,rfl⟩
      obtain ⟨y,hi,hq⟩ := lift r x
      exact ⟨y, Prod.ext hi hq⟩ }
  have : Module.Finite R L := by
    apply Module.Finite.of_injective ((LinearMap.fst R V W).comp L.subtype)
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    have e := (ModuleCat.mono_iff_injective i).mp inferInstance (show i x = i y from h)
    subst y
    rfl
  apply Module.Finite.of_surjective ((LinearMap.snd R V W).comp L.subtype)
  intro y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance y
  exact ⟨⟨_, x, rfl⟩, rfl⟩

/-- Only the two actions in degree n and on the derived object need to be
specified. Termwise compatibility is tested on the same chain maps. -/
theorem finite_derived (F : C ⥤ ModuleCat.{0} k) [F.Additive] {M : C}
    (P : ProjectiveResolution M) (n : ℕ)
    [Module R (F.obj (P.complex.X n))] [Module R ((F.leftDerived n).obj M)]
    (a : R → (M ⟶ M)) (b : R → (P.complex ⟶ P.complex))
    (comm : ∀ r, (b r).f 0 ≫ P.π.f 0 = P.π.f 0 ≫ a r)
    (term : ∀ (r : R) (x : F.obj (P.complex.X n)), F.map ((b r).f n) x = r • x)
    (out : ∀ (r : R) (x : (F.leftDerived n).obj M), (F.leftDerived n).map (a r) x = r • x)
    [Module.Finite R (F.obj (P.complex.X n))] :
    Module.Finite R ((F.leftDerived n).obj M) := by
  let K := (F.mapHomologicalComplex _).obj P.complex
  let e := P.isoLeftDerivedObj F n
  refine finite_subquotient R (V := F.obj (P.complex.X n)) (K.iCycles n)
    (K.homologyπ n ≫ e.inv) ?_
  intro r x
  let t := (F.mapHomologicalComplex _).map (b r)
  refine ⟨cyclesMap t n x, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]
    exact term r _
  · have h : e.inv ≫ (F.leftDerived n).map (a r) = homologyMap t n ≫ e.inv :=
      isoLeftDerivedObj_inv_naturality (a r) P P (b r) (comm r) F n
    rw [← out, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, Category.assoc, h,
      homologyπ_naturality_assoc]

end CatLib.Frobenius.Hochschild
