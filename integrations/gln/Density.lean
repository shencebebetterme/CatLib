/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:59:11 +08:00
-/
import integrations.gln.FunctionFields
import AnabelianGeometry.Foundations.GaloisRepresentations.TraceUniqueness.Chebotarev

/-! # Chebotarev for the geometric point tests -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Filter

variable {A G V : Type} [Group A] [TopologicalSpace A] {D : Set A}
  [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} {S : Set G} {r : ℕ}

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem TestCurve.dense (C : TestCurve D p ℓ) : Dense C.points := by
  have d : Dense {g : GK C.K | g⁻¹ ∈ C.points} :=
    dense_setOf_of_forall_frobAt C.global C.omitPlaces C.few fun v hv w hw g hg =>
      ⟨v,hv,g⁻¹,⟨w,hw,g,hg,rfl⟩,1,one_pos,pow_one _⟩
  apply ((Homeomorph.inv (GK C.K)).surjective.denseRange.dense_image
    (Homeomorph.inv (GK C.K)).continuous d).mono
  rintro _ ⟨g,hg,rfl⟩
  exact hg

theorem ThroughCurves.enough (lc : LC) (h : ThroughCurves D p ℓ)
    (pow : ∀ x ∈ D, ∀ n : ℕ, 0 < n → x^n ∈ D) : EnoughCurves D p ℓ := by
  refine ⟨h.nonempty,fun x hx y hy => ?_⟩
  obtain ⟨C,a,b⟩ := h.through x hx y hy
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  let curve : Curve D := ⟨ProfiniteGrp.of (GK C.K),C.map,C.cont,C.points,C.dense,C.test pow⟩
  refine ⟨curve,C.onto,a,b,⟨⟨places C.k C.K,C.ramified,?_,
    root_transfer_of_LC lc C.global C.hp C.hl⟩⟩⟩
  rintro z ⟨v,hv,hz⟩
  exact ⟨v,C.unramified v hv,hz⟩

theorem Input.specialFiber (lc : LC) (h : Input V ι S r) : FiniteFieldInput V ι S r := by
  refine h.mono fun p ⟨hp,κ,t⟩ => ⟨hp,κ,t.mono ?_⟩
  rintro q ⟨B,s,φ,hq,c,surj,covers,f⟩
  refine ⟨B,s,φ,hq,c,surj,covers,fun A => ?_⟩
  obtain ⟨X,w⟩ := f A
  exact ⟨X,w.curves.enough lc X.powers,w.near,w.source,w.target⟩

theorem periodic_of_LC (lc : LC) (h : PeriodicInput) : Sphere.PeriodicFiniteFields := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ _ m ι a
  exact (h hn w ρ d test r hr adm words F v hv ℓ m ι a).specialFiber lc

end CatLib.Frobenius.Gln
