/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.LeftComodule.Monoidal

/-! # Coquasitriangular forms classify braidings on left comodules

Evaluate a braiding on two copies of the regular comodule and apply
the counits. Naturality in all coefficient morphisms then recovers
each component, and the hexagons recover the two convolution laws.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory TensorProduct Coalgebra WithConv

universe u

namespace CatLib.LeftComod
open ComoduleBraiding

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

private theorem interchange_iff (r : H ⊗[k] H →ₗ[k] k) :
    toConv ((Algebra.linearMap k H).comp r) * toConv (LinearMap.mul' k H) =
      toConv (TensorProduct.lift (LinearMap.mul k H).flip) *
        toConv ((Algebra.linearMap k H).comp r) ↔
    ∀ h g : H,
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        r ((ℛ k h).left i ⊗ₜ (ℛ k g).left j) • ((ℛ k h).right i * (ℛ k g).right j) =
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        r ((ℛ k h).right i ⊗ₜ (ℛ k g).right j) • ((ℛ k g).left j * (ℛ k h).left i) := by
  constructor
  · intro e h g
    have t := LinearMap.congr_fun (congrArg WithConv.ofConv e) (h ⊗ₜ[k] g)
    simpa [← (ℛ k h).eq, ← (ℛ k g).eq, sum_tmul, tmul_sum,
      Finset.sum_comm (s := (ℛ k g).index), Algebra.smul_def, ← Algebra.commutes] using t
  · intro e
    refine WithConv.ext (TensorProduct.ext' fun h g => ?_)
    simpa [← (ℛ k h).eq, ← (ℛ k g).eq, sum_tmul, tmul_sum,
      Finset.sum_comm (s := (ℛ k g).index), Algebra.smul_def, ← Algebra.commutes] using e h g

/-- A coquasitriangular form gives a braiding on all left comodules. -/
theorem exists_braidedCategory (q : CoquasitriangularForm k H) :
    ∃ c : BraidedCategory (LeftComod k H), ∀ X Y : LeftComod k H,
      (c.braiding X Y).hom.1 = braidMap q.R.val.ofConv X.comodule.coact Y.comodule.coact := by
  let r := q.R.val.ofConv
  let t := (q.R⁻¹).val.ofConv
  have hs₁ := (convMul_eq_one_iff r t).mp q.R.mul_inv
  have hs₂ := (convMul_eq_one_iff t r).mp q.R.inv_mul
  have inv₁ : ∀ X Y : LeftComod k H,
      braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact ∘ₗ
        braidMap r X.comodule.coact Y.comodule.coact = LinearMap.id := fun X Y =>
    braidMap_comp_braidMap _ _ X.comodule.coassoc.symm Y.comodule.coassoc.symm
      X.comodule.counit Y.comodule.counit fun a b => by
        rw [Finset.sum_comm, mul_comm (counit a), ← hs₁ b a]
        simp
  have inv₂ : ∀ X Y : LeftComod k H,
      braidMap r X.comodule.coact Y.comodule.coact ∘ₗ
        braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact =
        LinearMap.id := fun X Y =>
    braidMap_comp_braidMap _ _ Y.comodule.coassoc.symm X.comodule.coassoc.symm
      Y.comodule.counit X.comodule.counit fun a b => by
        rw [← hs₂ a b]
        simp
  have hcomm := (interchange_iff r).mp q.interchange
  have hleft : ∀ g h l : H, r ((g * h) ⊗ₜ l) =
      ∑ i ∈ (ℛ k l).index,
        r (g ⊗ₜ (ℛ k l).left i) * r (h ⊗ₜ (ℛ k l).right i) := fun g h l => by
    simpa [r, ← (ℛ k l).eq] using
      LinearMap.congr_fun (congrArg WithConv.ofConv (q.mul_left g h)) l
  have hright : ∀ h l g : H, r (h ⊗ₜ (l * g)) =
      ∑ i ∈ (ℛ k h).index,
        r ((ℛ k h).left i ⊗ₜ g) * r ((ℛ k h).right i ⊗ₜ l) := fun h l g => by
    simpa [r, ← (ℛ k h).eq] using
      LinearMap.congr_fun (congrArg WithConv.ofConv (q.mul_right l g)) h
  refine ⟨{
    braiding := fun X Y => isoOfLinearEquiv
      (LinearEquiv.ofLinearMap (braidMap r X.comodule.coact Y.comodule.coact)
        (braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact)
        (inv₂ X Y) (inv₁ X Y))
      (tensorCoaction_comp_braidMap _ X.comodule.coassoc.symm Y.comodule.coassoc.symm hcomm)
    braiding_naturality_right := fun X {Y Z} f => Subtype.ext
      (braidMap_natural r (𝟙 X : X ⟶ X).2 f.2)
    braiding_naturality_left := fun {X Y} f Z => Subtype.ext
      (braidMap_natural r f.2 (𝟙 Z : Z ⟶ Z).2)
    hexagon_forward := fun X Y Z => Subtype.ext <| TensorProduct.ext_threefold fun x y z =>
      braidMap_tensorCoaction_right r X.comodule.coassoc.symm hleft x y z
    hexagon_reverse := fun X Y Z => Subtype.ext <| TensorProduct.ext' fun x t => ?_ },
    fun X Y => rfl⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => erw [tmul_add, map_add, map_add, h₁, h₂]
  | tmul y z => exact braidMap_tensorCoaction_left r Z.comodule.coassoc.symm hright x y z

/-- A natural family of colinear maps `X ⊗ Y ⟶ Y ⊗ X` is the family of one form. -/
theorem eq_braidMap_of_family (T : ∀ X Y : LeftComod k H, X ⊗ Y ⟶ Y ⊗ X)
    (hT : ∀ {X X' Y Y' : LeftComod k H} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ T X' Y' = T X Y ≫ (g ⊗ₘ f))
    (X Y : LeftComod k H) :
    let HH : LeftComod k H := regular k H
    (T X Y).1 = braidMap (LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
      ((T HH HH).1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ (TensorProduct.comm k H H).toLinearMap)
        X.comodule.coact Y.comodule.coact := by
  intro HH
  refine eq_braidMap_of_natural X.comodule.counit Y.comodule.counit _ _ fun f g => ?_
  let F : X ⟶ HH := ⟨matCoeff X.comodule.coact f, comul_comp_matCoeff f X.comodule.coassoc.symm⟩
  let G : Y ⟶ HH := ⟨matCoeff Y.comodule.coact g, comul_comp_matCoeff g Y.comodule.coassoc.symm⟩
  exact (congrArg Subtype.val (hT F G)).symm

/-- Every braiding is induced by a form whose underlying functional
is read off from the regular component. -/
theorem exists_form_of_braidedCategory (c : BraidedCategory (LeftComod k H)) :
    ∃ q : CoquasitriangularForm k H, ∀ X Y : LeftComod k H,
      (c.braiding X Y).hom.1 = braidMap q.R.val.ofConv X.comodule.coact Y.comodule.coact := by
  let HH : LeftComod k H := regular k H
  let R : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
    ((c.braiding HH HH).hom.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  let S : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
    ((c.braiding HH HH).inv.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  have nat : ∀ {X X' Y Y' : LeftComod k H} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ (c.braiding X' Y').hom = (c.braiding X Y).hom ≫ (g ⊗ₘ f) := by
    intro X X' Y Y' f g
    exact @BraidedCategory.braiding_naturality _ _ _ c _ _ _ _ f g
  have hR : ∀ X Y : LeftComod k H,
      (c.braiding X Y).hom.1 = braidMap R X.comodule.coact Y.comodule.coact := fun X Y =>
    eq_braidMap_of_family (fun X Y => (c.braiding X Y).hom) nat X Y
  have hS : ∀ X Y : LeftComod k H,
      (c.braiding Y X).inv.1 = braidMap S X.comodule.coact Y.comodule.coact := fun X Y =>
    eq_braidMap_of_family (fun X Y => (c.braiding Y X).inv)
      (fun {X X' Y Y'} f g => by rw [Iso.comp_inv_eq, Category.assoc, nat, Iso.inv_hom_id_assoc])
      X Y
  have hRS : braidMap S comul comul ∘ₗ braidMap R (comul (R := k) (A := H)) comul =
      LinearMap.id := by
    have h : ((c.braiding HH HH).hom ≫ (c.braiding HH HH).inv).1 = LinearMap.id :=
      congrArg Subtype.val (c.braiding HH HH).hom_inv_id
    exact (congr_arg₂ LinearMap.comp (hS HH HH).symm (hR HH HH).symm).trans h
  have hSR : braidMap R comul comul ∘ₗ braidMap S (comul (R := k) (A := H)) comul =
      LinearMap.id := by
    have h : ((c.braiding HH HH).inv ≫ (c.braiding HH HH).hom).1 = LinearMap.id :=
      congrArg Subtype.val (c.braiding HH HH).inv_hom_id
    exact (congr_arg₂ LinearMap.comp (hR HH HH).symm (hS HH HH).symm).trans h
  have e₁ : WithConv.toConv R *
      WithConv.toConv (S ∘ₗ (TensorProduct.comm k H H).toLinearMap) = 1 :=
    (convMul_eq_one_iff _ _).2 fun a b => by
      rw [Finset.sum_comm, mul_comm (counit a), ← sum_eq_of_braidMap_comp_braidMap R S hRS b a]
      simp
  have e₂ : WithConv.toConv (S ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
      WithConv.toConv R = 1 :=
    (convMul_eq_one_iff _ _).2 fun a b => by
      rw [← sum_eq_of_braidMap_comp_braidMap S R hSR a b]
      simp
  refine ⟨⟨⟨_, _, e₁, e₂⟩, ?_, ?_, ?_⟩, hR⟩
  · intro l g
    apply WithConv.ext
    refine LinearMap.ext fun h => ?_
    have hex := LinearMap.congr_fun (congrArg Subtype.val (c.hexagon_reverse HH HH HH))
      (l ⊗ₜ[k] (g ⊗ₜ[k] h))
    change (TensorProduct.assoc k H H H).symm
      ((c.braiding (HH ⊗ HH) HH).hom.1 ((l ⊗ₜ g) ⊗ₜ h)) =
      ((c.braiding HH HH).hom.1.rTensor H) ((TensorProduct.assoc k H H H).symm
        (l ⊗ₜ (c.braiding HH HH).hom.1 (g ⊗ₜ h))) at hex
    rw [hR, hR] at hex
    exact (mulRight_of_hexagon R l g h hex).trans (by simp [LinearMap.convMul_apply, ← (ℛ k h).eq])
  · intro g h
    apply WithConv.ext
    refine LinearMap.ext fun l => ?_
    have hex := LinearMap.congr_fun (congrArg Subtype.val (c.hexagon_forward HH HH HH))
      ((l ⊗ₜ[k] g) ⊗ₜ[k] h)
    change TensorProduct.assoc k H H H ((c.braiding HH (HH ⊗ HH)).hom.1 (l ⊗ₜ (g ⊗ₜ h))) =
      ((c.braiding HH HH).hom.1.lTensor H)
        (TensorProduct.assoc k H H H ((c.braiding HH HH).hom.1 (l ⊗ₜ g) ⊗ₜ h)) at hex
    rw [hR, hR] at hex
    exact (mulLeft_of_hexagon R l g h hex).trans (by simp [LinearMap.convMul_apply, ← (ℛ k l).eq])
  · have hcol : tensorCoaction comul comul ∘ₗ (c.braiding HH HH).hom.1 =
        ((c.braiding HH HH).hom.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H).lTensor H ∘ₗ
          tensorCoaction comul comul := (c.braiding HH HH).hom.2
    rw [hR] at hcol
    exact (interchange_iff R).mpr fun h g => intertwine_of_colinear R hcol g h

/-- The form recovered from a braiding by the two counits. -/
theorem read_form (c : BraidedCategory (LeftComod k H)) (q : CoquasitriangularForm k H)
    (hq : ∀ X Y, (c.braiding X Y).hom.1 =
        braidMap q.R.val.ofConv X.comodule.coact Y.comodule.coact) (a b : H) :
    q.R.val (a ⊗ₜ[k] b) = LinearMap.mul' k k (TensorProduct.map counit counit
      ((c.braiding (regular k H) (regular k H)).hom.1 (b ⊗ₜ[k] a))) := by
  rw [hq]
  change _ = LinearMap.mul' k k (TensorProduct.map counit counit
    (braidMap q.R.val.ofConv comul comul (b ⊗ₜ[k] a)))
  rw [functional_braidMap, matCoeff_comul_counit, matCoeff_comul_counit]

/-- Classification of braidings by coquasitriangular forms. -/
def braidingEquiv (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    CoquasitriangularForm k H ≃ BraidedCategory (LeftComod k H) where
  toFun q := (exists_braidedCategory q).choose
  invFun c := (exists_form_of_braidedCategory c).choose
  left_inv q := by
    let c := (exists_braidedCategory q).choose
    have hc := (exists_braidedCategory q).choose_spec
    let p := (exists_form_of_braidedCategory c).choose
    have e : p.R = q.R := by
      refine Units.ext (WithConv.ext (TensorProduct.ext' fun a b => ?_))
      exact (read_form c p (exists_form_of_braidedCategory c).choose_spec a b).trans
        (read_form c q hc a b).symm
    change p = q
    generalize p = p' at e ⊢
    cases p'
    cases q
    congr
  right_inv c := by
    let q := (exists_form_of_braidedCategory c).choose
    have e : (exists_braidedCategory q).choose.braiding = c.braiding :=
      funext fun X => funext fun Y => Iso.ext (Subtype.ext
        (((exists_braidedCategory q).choose_spec X Y).trans
          ((exists_form_of_braidedCategory c).choose_spec X Y).symm))
    change (exists_braidedCategory q).choose = c
    generalize (exists_braidedCategory q).choose = d at e ⊢
    cases c
    cases d
    cases e
    rfl

theorem braidingEquiv_apply (q : CoquasitriangularForm k H) (X Y : LeftComod k H) :
    ((braidingEquiv k H q).braiding X Y).hom.1 =
      braidMap q.R.val.ofConv X.comodule.coact Y.comodule.coact :=
  (exists_braidedCategory q).choose_spec X Y

theorem braidingEquiv_symm_apply (c : BraidedCategory (LeftComod k H)) (a b : H) :
    ((braidingEquiv k H).symm c).R.val (a ⊗ₜ[k] b) =
      LinearMap.mul' k k (TensorProduct.map counit counit
        ((c.braiding (regular k H) (regular k H)).hom.1 (b ⊗ₜ[k] a))) :=
  read_form c _ (exists_form_of_braidedCategory c).choose_spec a b

end CatLib.LeftComod
