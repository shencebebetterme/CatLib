/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:33:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # Recognizing finite abelian categories by a projective generator

In a Hom-finite length category a projective separator gives projective
covers and finitely many isomorphism classes of simples. The free algebra
on such a generator can therefore establish finiteness for monad algebras.
See EGNO, *Tensor Categories*, §1.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C]

/-- A simple quotient of `X` occurs among the factors of any composition series of `X`. -/
theorem ObjectCompositionSeries.mem_factors_of_nonzero {X S : C} [Simple S]
    (series : ObjectCompositionSeries X) {f : X ⟶ S} (nz : f ≠ 0) :
    SimpleClass.of S ∈ series.factors := by
  induction series with
  | zero hx => exact (nz (hx.eq_zero_of_src f)).elim
  | snoc T ex simple prev ih =>
    by_cases z : T.f ≫ f = 0
    · obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' ex.gIsCokernel f z
      change T.g ≫ g = f at hg
      change T.X₃ ⟶ S at g
      have ng : g ≠ 0 := fun zero => nz (by simp [← hg,zero])
      let := isIso_of_hom_simple ng
      exact Multiset.mem_cons.mpr (Or.inl (SimpleClass.of_eq_iff.mpr ⟨(asIso g).symm⟩))
    · exact Multiset.mem_cons.mpr (Or.inr (ih z))

/-- A separator admits a nonzero map to every simple object. -/
theorem IsSeparator.exists_nonzero_to_simple {G : C} (sep : IsSeparator G) (S : C) [Simple S] :
    ∃ f : G ⟶ S, f ≠ 0 := by
  by_contra! h
  apply id_nonzero S
  exact (Preadditive.isSeparator_iff G).mp sep _ (fun f => by simp [h f])

/-- The simple classes occur among the finitely many composition factors of a separator. -/
theorem HasFiniteLength.finite_simples_of_separator {G : C} (finite : HasFiniteLength G)
    (sep : IsSeparator G) : Finite (SimpleClass C) := by
  classical
  obtain ⟨series⟩ := finite
  apply Finite.of_surjective (fun i : ↥series.factors.toFinset => i.val)
  intro s
  obtain ⟨f,nz⟩ := IsSeparator.exists_nonzero_to_simple sep s.rep
  exact ⟨⟨s, by simpa using series.mem_factors_of_nonzero nz⟩, rfl⟩

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C] {G : C}

private theorem mono_of_minimal_image (sep : IsSeparator G) {P I : C}
    (r : P ⟶ I) [IsSplitEpi r]
    (lower : Module.finrank k (G ⟶ P) ≤ Module.finrank k (G ⟶ I)) : Mono r := by
  let L := Linear.rightComp k G r
  have surj : Function.Surjective L := fun f => ⟨f ≫ section_ r, by simp [L]⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) (le_antisymm lower (LinearMap.finrank_le_finrank_of_surjective surj))).mpr surj
  constructor
  intro Z f g eq
  apply sep.def
  intro b
  apply inj
  change (b ≫ f) ≫ r = (b ≫ g) ≫ r
  simp [Category.assoc, eq]

/-- A projective epimorphism onto `X` with minimal `dim Hom(G,P)` is a
projective cover. A power of every endomorphism over `X` has a split image. -/
theorem isProjectiveCover_of_minimal {P X : C} [Projective P] (p : P ⟶ X) [Epi p]
    (sep : IsSeparator G) (minimal : ∀ {Q : C} (q : Q ⟶ X) [Projective Q] [Epi q],
      Module.finrank k (G ⟶ P) ≤ Module.finrank k (G ⟶ Q)) : IsProjectiveCover p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro Q q proj ep
  let g := Projective.factorThru q p
  let l := Projective.factorThru p q
  let u := End.of (l ≫ g)
  have hu : u.asHom ≫ p = p := by simp [u, l, g, Category.assoc]
  have over (n : ℕ) : (u ^ n).asHom ≫ p = p := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, Category.assoc, ih, hu]
  let : FiniteDimensional k (End P) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨n,npos,b,hb⟩ := exists_power_generalizedInverse k u
  let t := (u ^ n).asHom
  let re := retractImageOfGeneralizedInverse t b.asHom (congrArg End.asHom hb)
  let : Projective (image t) := re.projective
  let : Epi (image.ι t ≫ p) := epi_of_epi_fac
    (show factorThruImage t ≫ image.ι t ≫ p = p by rw [image.fac_assoc]; exact over n)
  let : Mono (factorThruImage t) := mono_of_minimal_image k sep re.r (minimal (image.ι t ≫ p))
  let : Mono t := by rw [← image.fac t]; infer_instance
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
  have : Mono (u.asHom ≫ (u ^ m).asHom) := by simpa [t, pow_succ] using ‹Mono t›
  have mu := mono_of_mono u.asHom (u ^ m).asHom
  let L := Linear.rightComp k P u.asHom
  obtain ⟨v,hv⟩ := L.surjective_of_injective (fun _ _ e => (cancel_mono u.asHom).mp e) (𝟙 P)
  let : IsSplitEpi u.asHom := IsSplitEpi.mk' ⟨v,hv⟩
  let : Epi (l ≫ g) := inferInstanceAs (Epi u.asHom)
  exact ⟨g, epi_of_epi l g, Projective.factorThru_comp ..⟩

/-- A locally finite abelian category with projective separator `G` is finite abelian. -/
theorem FiniteAbelianCategory.ofProjectiveSeparator (G : C) [Projective G] (sep : IsSeparator G) :
    FiniteAbelianCategory k C := by
  classical
  have covers (S : C) [Simple S] : ∃ (P : C) (p : P ⟶ S), IsProjectiveCover p := by
    let pred (n : ℕ) := ∃ (P : C) (p : P ⟶ S), Projective P ∧ Epi p ∧ Module.finrank k (G ⟶ P) = n
    obtain ⟨f,nz⟩ := IsSeparator.exists_nonzero_to_simple sep S
    have ex : ∃ n, pred n := ⟨_, G, f, inferInstance, epi_of_nonzero_to_simple nz, rfl⟩
    obtain ⟨P,p,proj,ep,dim⟩ := Nat.find_spec ex
    exact ⟨P,p,isProjectiveCover_of_minimal k p sep (fun q _ _ => dim.trans_le
      (Nat.find_min' ex ⟨_,q,inferInstance,inferInstance,rfl⟩))⟩
  exact { (inferInstance : LocallyFinite k C) with
    finite_simples := (LocallyFinite.finite_length (k := k) G).finite_simples_of_separator sep
    exists_cover := covers
    presentation := fun X => presentationOfSimpleCovers covers (LocallyFinite.finite_length (k := k) X) }

section Equivalence
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [Linear k A]
  [Linear k B] [FiniteAbelianCategory k B]

/-- A linear equivalence `A ≃ B` transports finite abelianness. The inverse
image of a projective separator of `B` generates `A`. -/
theorem FiniteAbelianCategory.ofLinearEquivalence (e : A ≌ B) [e.functor.Linear k] :
    FiniteAbelianCategory k A := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : LocallyFinite k A := {
    hom_finite := fun X Y => FiniteDimensional.of_injective (e.functor.mapLinearMap k) e.functor.map_injective
    finite_length := HasFiniteLength.of_faithful_exact k e.functor }
  obtain ⟨P,proj,gen⟩ := FiniteAbelianCategory.exists_projective_separator (C := B) k
  let : Projective (e.inverse.obj P) := e.symm.toAdjunction.map_projective P proj
  exact FiniteAbelianCategory.ofProjectiveSeparator k (e.inverse.obj P) (gen.leftAdjoint_obj e.symm.toAdjunction)
end Equivalence

end CatLib
