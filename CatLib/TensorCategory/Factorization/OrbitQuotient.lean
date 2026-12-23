/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:38:23 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.StablePair

/-! # Subquotients of products and Basak–Gelaki Question 3.4 -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FiniteFactorization

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]


omit [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive] [IsTensorFunctor k j] in
private theorem pair_epi {X : A} {Y : C} {W : B} (f : i.obj X ⊗ j.obj Y ⟶ W) [Epi f]
    (P : A) (Q : C) : ∃ r : i.obj (P ⊗ X) ⊗ j.obj (Y ⊗ Q) ⟶ (i.obj P ⊗ W) ⊗ j.obj Q, Epi r := by
  have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj P)) f
  have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj P) ⊗ₘ f) (𝟙 (j.obj Q))
  exact ⟨(pair_translate k i j P X Y Q).hom ≫ ((𝟙 (i.obj P) ⊗ₘ f) ⊗ₘ 𝟙 (j.obj Q)),
    by infer_instance⟩

private theorem evaluate_pair (P : A) (Q : C) (a : 0 < fpDim k P) (b : 0 < fpDim k Q)
    (W : B) : ∃ r : (i.obj (Pᘁ) ⊗ ((i.obj P ⊗ W) ⊗ j.obj Q)) ⊗ j.obj (ᘁQ) ⟶ W, Epi r := by
  have := RingCategory.simpleUnit (C := A) k
  have := RingCategory.simpleUnit (C := C) k
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  have := (coevaluation_mono_evaluation_epi P (Pᘁ : A)
    (fun z => a.ne' ((fpDim_eq_zero_iff k _).mpr ((IsZero.iff_id_eq_zero P).mpr z)))).2
  have := (coevaluation_mono_evaluation_epi (ᘁQ : C) Q
    (fun z => ?_)).2
  · let u := (Functor.Monoidal.μIso i (Pᘁ) P).hom ≫ i.map (ε_ P (Pᘁ)) ≫ (Functor.Monoidal.εIso i).inv
    let v := (Functor.Monoidal.μIso j Q (ᘁQ)).hom ≫ j.map (ε_ (ᘁQ) Q) ≫ (Functor.Monoidal.εIso j).inv
    have : Epi u := by unfold u; infer_instance
    have : Epi v := by unfold v; infer_instance
    let e : (i.obj (Pᘁ) ⊗ ((i.obj P ⊗ W) ⊗ j.obj Q)) ⊗ j.obj (ᘁQ) ≅
        ((i.obj (Pᘁ) ⊗ i.obj P) ⊗ W) ⊗ (j.obj Q ⊗ j.obj (ᘁQ)) :=
      tensorIso ((α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _).symm (Iso.refl _)) (Iso.refl _) ≪≫ α_ _ _ _
    have := MultiringCategory.epi_tensorHom k u (𝟙 W)
    have := MultiringCategory.epi_tensorHom k (u ⊗ₘ 𝟙 W) v
    exact ⟨e.hom ≫ ((u ⊗ₘ 𝟙 W) ⊗ₘ v) ≫ (ρ_ _).hom ≫ (λ_ _).hom,by infer_instance⟩
  · apply b.ne'
    apply (fpDim_eq_zero_iff k _).mpr
    apply (IsZero.iff_id_eq_zero Q).mpr
    have e : ε_ (ᘁQ) Q = 0 := by
      have a : 𝟙 (Q ⊗ (ᘁQ : C)) = 0 := by rw [← id_tensorHom_id,z];simp
      exact ((IsZero.iff_id_eq_zero _).mpr a).eq_zero_of_src _
    have t := ExactPairing.coevaluation_evaluation (ᘁQ : C) Q
    simpa [e] using congrArg (fun f => (ρ_ Q).inv ≫ f ≫ (λ_ Q).hom) t.symm

/-- The subquotient closure of the products equals their quotient closure.
This does not require disjointness or exactness of the two-sided action. -/
theorem orbit_quotient {Z : B} (z : Orbit (k := k) i j Z) :
    ∃ (X : A) (Y : C) (f : i.obj X ⊗ j.obj Y ⟶ Z), Epi f := by
  obtain ⟨X,Y,W,m,p,hm,hp⟩ := z
  obtain ⟨P,Q,a,b,f,hf⟩ := split_after_translation k i j m
  obtain ⟨g,hg⟩ := pair_epi k i j f (Pᘁ) (ᘁQ)
  obtain ⟨r,hr⟩ := evaluate_pair k i j P Q a b W
  exact ⟨_,_,g ≫ r ≫ p,by infer_instance⟩

variable {k i j} [i.Full] [j.Full] (d : Disjoint (k := k) i j)
include d

/-- Basak–Gelaki Question 3.4. Trivial intersection suffices in all
characteristics, with no two-sided exactness assumption. -/
theorem Disjoint.simple_pair (X : A) (Y : C) [Simple X] [Simple Y] :
    Simple (i.obj X ⊗ j.obj Y) := by
  have r : Module.finrank k (i.obj X ⊗ j.obj Y ⟶ i.obj X ⊗ j.obj Y) = 1 := by
    rw [d.rank_pair,finrank_endomorphism_simple_eq_one k,finrank_endomorphism_simple_eq_one k,one_mul]
  constructor
  intro W m mono
  constructor
  · intro iso z
    obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq r.symm)
    exact nf ((IsZero.of_epi_eq_zero m z).eq_zero_of_src _)
  intro nz
  obtain ⟨P,Q,p,ep⟩ := orbit_quotient k i j (Z := W) ⟨X,Y,W,m,𝟙 _,mono,inferInstance⟩
  obtain ⟨U,V,su,sv,f,nf⟩ := simple_probe (k := k) p
    (fun e => nz ((IsZero.of_epi_eq_zero p e).eq_zero_of_src m))
  obtain ⟨⟨a⟩,⟨b⟩⟩ := unique_pair d (f := f ≫ m)
    (fun e => nf ((cancel_mono m).mp (by rw [e,zero_comp])))
  let e := tensorIso (i.mapIso a) (j.mapIso b)
  have ne : e.inv ≫ f ≫ m ≠ 0 := by
    intro z
    apply nf
    apply (cancel_mono m).mp
    apply (cancel_epi e.inv).mp
    rw [z,zero_comp,comp_zero]
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one r ne (𝟙 _)
  have fac : (t • (e.inv ≫ f)) ≫ m = 𝟙 _ := by rw [Linear.smul_comp,Category.assoc,ht]
  let := epi_of_epi_fac fac
  exact isIso_of_mono_of_epi m

end FiniteFactorization
end CatLib
