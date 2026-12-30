/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:07:21 +08:00
-/
import integrations.gln.Reducible
import integrations.gln.Density

/-! # Lifting a system to a new place on a vertical curve

The map from this curve to the ambient space need not be surjective
on fundamental groups. Use the function field of the curve and the
description of the fundamental group as a quotient by inertia.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Module Set

variable {p ℓ : ℕ} {P : ProfiniteGrp} {U : Set P}

/-- A function field presentation of the points and fundamental group.
The omitted places may be ramified. -/
structure Presentation (U : Set P) (p ℓ : ℕ) where
  field : TestCurve U p ℓ
  exhaustive : U ⊆ field.map '' field.points
  generated : (field.map.ker : Set (GK field.K)) ⊆ closure (Subgroup.normalClosure
    {g | ∃ v ∉ field.omitPlaces, g ∈ (places field.k field.K).inertia v} : Set (GK field.K))

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A.Total V}

theorem Presentation.lift (lc : LC) (k0 : K0)
    (h : Presentation (P := P) U p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) {f : P →* A.Total} (cf : Continuous f)
    (u : ∀ x ∈ U, UnitsAt ι.toRingHom ρ (f x)) :
    ∃ τ : Representation ℂ P V, PlaceContinuous ι.toRingHom τ ∧
      ∀ x ∈ U, character τ x = character ρ (f x) := by
  let C := h.field
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  let σ : Gal C.K p (finrank ℂ V) :=
    ⟨adicMatrices κ (pull ρ (f.comp C.map)),adicMatrices.cont (κ := κ)
      (ρ := pull ρ (f.comp C.map)) (c.comp (cf.comp C.cont)),
      A.curve_coefficients d c (f.comp C.map)⟩
  have unr (v : FunctionFieldLanglands.P C.k C.K) (hv : v ∉ C.omitPlaces) : σ.Unr v := by
    intro w hw g hg
    apply Units.ext
    change matrixPlace V κ (ρ (f (C.map g))) = 1
    rw [C.unramified v hv g ⟨w,hw,hg⟩,map_one,map_one ρ,map_one]
  have ram : (σ.Ram C.k).Finite := by
    apply (C.few.image (fun v => v.1)).subset
    rintro _ ⟨v,rfl,hv⟩
    exact ⟨v,Classical.byContradiction fun z => hv (unr v z),rfl⟩
  obtain ⟨_,v,hv,g,hg,_⟩ := C.dense.nonempty
  let e := (κ.symm.trans ι).toRingHom
  have unit : ∀ z ∈ (σ.ρ g).val.charpoly.roots, ‖e z‖ = 1 := by
    intro z hz
    change z ∈ (matrixPlace V κ (ρ (f (C.map g)))).charpoly.roots at hz
    rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    change ‖ι (κ.symm (κ a))‖ = 1
    rw [RingEquiv.symm_apply_apply]
    exact u _ (C.images v hv g hg) a ha
  obtain ⟨M,t,w⟩ := transfer_reducible lc k0 C.global C.hp C.hl e σ ram hg unit
  obtain ⟨τ,ct,l⟩ := representation_of_matrices (V := V) ι M t
  obtain ⟨π,cp,b⟩ := Curve.factor_of_generators C.map C.cont C.onto τ ct h.generated (by
    rintro y ⟨j,hj,hy⟩
    apply (matrixPlace V ι).injective
    rw [l,(w j (unr j hj)).1 y hy,Units.val_one,map_one])
  refine ⟨π,cp,fun x hx => ?_⟩
  obtain ⟨_,⟨j,hj,y,hy,m,_,rfl⟩,rfl⟩ := h.exhaustive hx
  have eq := (w j (unr j hj)).2 y hy
  rw [← l y] at eq
  have poly := matrixPlace.compare_roots κ ι (ρ (f (C.map y))) (τ y) eq
  change character π (C.map (y ^ m)) = character ρ (f (C.map (y ^ m)))
  rw [character,character,b,map_pow C.map,map_pow f,map_pow ρ,map_pow τ]
  exact (powers_of_charpoly poly m).symm

omit [Fact p.Prime] [Fact ℓ.Prime] in
/-- All the unramified Frobenius elements already suffice for density. -/
theorem Presentation.dense (h : Presentation (P := P) U p ℓ) : Dense U := by
  let C := h.field
  have d : Dense {g : GK C.K | C.map g⁻¹ ∈ U} :=
    dense_setOf_of_forall_frobAt C.global C.omitPlaces C.few fun v hv w hw g hg =>
      C.images v hv _ ⟨w,hw,g,hg,rfl⟩
  let inv := Homeomorph.inv (GK C.K)
  apply (C.onto.denseRange.dense_image C.cont
    (inv.surjective.denseRange.dense_image inv.continuous d)).mono
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact hg

end CatLib.Frobenius.Gln
