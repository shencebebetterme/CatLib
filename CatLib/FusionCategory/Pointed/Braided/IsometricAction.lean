/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:24:00 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.FusionCategory.Pointed.Isometry
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Extension.LiftEquivariantization
public import CatLib.TensorCategory.Extension.CardPower
import CatLib.Models.GradedVec.Twist.BraidedFunctorIso
import CatLib.TensorCategory.Semisimple.GradingCharacter
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Braided lifts of isometric actions on a pointed model

An isometric permutation of the degrees lifts to a braided equivalence,
whose class is detected on lines. When raising to the order of the acting
group has a power inverse on the degree group, the same holds on tensor
automorphisms of the identity. Averaging gives a coherent action, unique
up to isomorphism over the prescribed permutations. The same conclusion
holds for averaging by a conjugation-stable inverse pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open BraidedAutEquivClass CategoricalGroupAction

/-- An isometric action together with a contraction on the degree group. -/
structure IsometricAction (G : Type*) [Group G] [Fintype G] {H : Type}
    [CommGroup H] [Fintype H] (v : cocycles H ℂˣ) where
  onDegrees : G →* MulAut H
  isometry : ∀ g a, v.val.2 (onDegrees g a) (onDegrees g a) = v.val.2 a a
  averaging : TwistedAveraging onDegrees

namespace IsometricAction
variable {G : Type*} [Group G] [Fintype G] {H : Type} [CommGroup H] [Fintype H]
  {v : cocycles H ℂˣ} (K : IsometricAction G v)

def Realizes (g : G) (T : LinearBraidedEquivalence ℂ (RibbonModel v) (RibbonModel v)) :=
  ∀ a, Nonempty (T.equiv.functor.obj (RibbonModel.line v a) ≅ RibbonModel.line v (K.onDegrees g a))

theorem exists_permutation (g : G) :
    ∃ T : LinearBraidedEquivalence ℂ (RibbonModel v) (RibbonModel v), Realizes K g T := by
  exact (exists_equivalence_on_simples_iff (k := ℂ)
    (x := RibbonModel.line v) (y := RibbonModel.line v)
    (q := fun a => v.val.2 a a) (r := fun a => v.val.2 a a)
    (line_groupOfSimples v) (line_groupOfSimples v) (self_line v) (self_line v)
    (K.onDegrees g)).mpr (K.isometry g)

private theorem same_permutation (g : G)
    {S T : LinearBraidedEquivalence ℂ (RibbonModel v) (RibbonModel v)}
    (u : Realizes K g S) (w : Realizes K g T) : of S = of T := by
  apply of_eq_iff.mpr
  apply exists_monoidalIso_of_lineIso v v S.equiv.functor T.equiv.functor
  exact fun a => ⟨(u a).some ≪≫ (w a).some.symm⟩

/-- Degree permutations define a homomorphism to the group of braided autoequivalence classes. -/
def classes : G →* BraidedAutEquivClass ℂ (RibbonModel v) where
  toFun g := of (exists_permutation K g).choose
  map_one' := by
    apply same_permutation K 1 (T := LinearBraidedEquivalence.refl) (exists_permutation K 1).choose_spec
    intro a
    rw [map_one]
    exact ⟨Iso.refl _⟩
  map_mul' g h := by
    rw [of_mul]
    apply same_permutation K (g*h) (exists_permutation K (g*h)).choose_spec
    intro a
    rw [map_mul]
    exact ⟨(exists_permutation K g).choose.equiv.functor.mapIso
      ((exists_permutation K h).choose_spec a).some ≪≫
      ((exists_permutation K g).choose_spec (K.onDegrees h a)).some⟩

theorem represents_iff (g : G) (T : LinearBraidedEquivalence ℂ (RibbonModel v) (RibbonModel v)) :
    of T = classes K g ↔ Realizes K g T := by
  constructor
  · intro h a
    obtain ⟨i,_⟩ := of_eq_iff.mp (show of T = of (exists_permutation K g).choose from h)
    exact ⟨i.app _ ≪≫ ((exists_permutation K g).choose_spec a).some⟩
  · exact fun h => same_permutation K g h (exists_permutation K g).choose_spec

/-- The character obtained by evaluating on the homogeneous lines. -/
private def scalarCharacter (s : TensorIdentityAut (RibbonModel v)) : H →* ℂˣ := by
  let e := RibbonModel.labels v
  have d (a : H) : (e a).rep ≅ RibbonModel.line v a := SimpleClass.repOfIso (RibbonModel.line v a)
  have mul (a c : H) :
      s.simpleScalar ℂ (e (a*c)) = s.simpleScalar ℂ (e a) * s.simpleScalar ℂ (e c) := by
    let j := d (a*c) ≪≫ ((line_groupOfSimples v).tensor_iso a c).some.symm ≪≫ ((d a).symm ⊗ᵢ (d c).symm)
    apply s.simpleScalar_tensor ℂ _ _ _ (f := j.hom)
    intro h
    exact id_nonzero _ (by rw [← j.hom_inv_id,h,Limits.zero_comp])
  exact MonoidHom.mk' (fun a => s.simpleScalar ℂ (e a)) mul

private theorem coefficient_scalar (g : G) (s : TensorIdentityAut (RibbonModel v)) (a : H) :
    scalarCharacter (coefficients (classes K) g s) a =
      scalarCharacter s (K.onDegrees g⁻¹ a) := by
  let R := representatives (classes K)
  let e := RibbonModel.labels v
  let b := K.onDegrees g⁻¹ a
  let d (c : H) : (e c).rep ≅ RibbonModel.line v c := SimpleClass.repOfIso (RibbonModel.line v c)
  have mul : K.onDegrees g b = a := by
    dsimp [b]
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  let i : (R.F g).obj (e b).rep ≅ (e a).rep := (R.F g).mapIso (d b) ≪≫
    ((represents_iff K g _).mp (R.represents g) b).some ≪≫
    eqToIso (congrArg (RibbonModel.line v) mul) ≪≫ (d a).symm
  have nz : i.hom ≠ 0 := fun h => id_nonzero _ (by rw [← i.inv_hom_id,h,Limits.comp_zero])
  have eq := (coefficients (classes K) g s).naturality i.hom
  rw [R.coefficients_app, s.simpleScalar_spec ℂ, (R.F g).map_smul, (R.F g).map_id,
    TensorIdentityAut.simpleScalar_spec ℂ, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp,Category.comp_id] at eq
  exact Units.ext (smul_left_injective ℂ nz eq)

omit [Group G] in
theorem identity_card_pow (p : ∃ n : ℕ, ∀ a : H, (a ^ Fintype.card G) ^ n = a) :
    ∃ n : ℕ, ∀ s : TensorIdentityAut (RibbonModel v), (s ^ Fintype.card G) ^ n = s := by
  obtain ⟨n,hn⟩ := p
  refine ⟨n, fun s => ?_⟩
  let ss := IsMultifusionCategory.semisimple ℂ (C := RibbonModel v)
  let χ := TensorIdentityAut.characterEquiv ℂ ss
  let e := RibbonModel.labels v
  let f := scalarCharacter s
  apply χ.injective
  rw [map_pow,map_pow]
  apply MonoidHom.ext
  intro g
  obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful ℂ ss g
  obtain ⟨a,rfl⟩ := e.surjective i
  rw [MonoidHom.pow_apply,MonoidHom.pow_apply]
  change (s.character ℂ ss _ ^ Fintype.card G) ^ n = s.character ℂ ss _
  rw [TensorIdentityAut.character_degree]
  change (f a ^ Fintype.card G) ^ n = f a
  rw [← map_pow,← map_pow,hn]

theorem identity_averaging : TwistedAveraging (coefficients (classes K)) := by
  cases K.averaging with
  | power p => exact .power (identity_card_pow p)
  | pair t stable sum =>
    refine .pair t stable fun s => ?_
    let ss := IsMultifusionCategory.semisimple ℂ (C := RibbonModel v)
    let χ := TensorIdentityAut.characterEquiv ℂ ss
    let e := RibbonModel.labels v
    apply χ.injective
    rw [map_mul,map_pow]
    apply MonoidHom.ext
    intro g
    obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful ℂ ss g
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [MonoidHom.mul_apply,MonoidHom.pow_apply]
    change (TensorIdentityAut.character ℂ ss _ _ * TensorIdentityAut.character ℂ ss _ _) =
      s.character ℂ ss _ ^ 3
    rw [TensorIdentityAut.character_degree,TensorIdentityAut.character_degree,
      TensorIdentityAut.character_degree]
    change scalarCharacter (coefficients (classes K) t s) a *
      scalarCharacter (coefficients (classes K) t⁻¹ s) a = scalarCharacter s a ^ 3
    rw [coefficient_scalar,coefficient_scalar,inv_inv,mul_comm,← map_mul,sum,map_pow]

/-- A coherent realization of the given permutations in the braided category. -/
def lift : Lift (classes K) := (lift_of_averaging _ (identity_averaging K)).some

theorem acts (g : G) (a : H) :
    letI := (lift K).action
    Nonempty ((act (RibbonModel v) g).obj (RibbonModel.line v a) ≅ RibbonModel.line v (K.onDegrees g a)) :=
  (represents_iff K g _).mp ((lift K).represents g) a

/-- The equivariantization of the chosen braided lift. -/
def Model := letI := (lift K).action; EquivariantObject G (RibbonModel v)

instance : Category (Model K) := by
  let := (lift K).action
  exact (inferInstance : Category (EquivariantObject G (RibbonModel v)))

instance : BraidedFusionCategory ℂ (Model K) := by
  let := (lift K).action
  let := (lift K).tensor
  let := (lift K).braided
  exact BraidedFusionCategory.ofExisting ℂ (EquivariantObject G (RibbonModel v))

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    [CategoricalGroupAction G D] [TensorGroupAction ℂ G D] [IsBraidedGroupAction G D]

/-- An action admitting a compatible marking gives the same equivariantization. -/
theorem comparison (x : H → D) (hx : TensorCategory.IsGroupOfSimples x)
    (spin_x : ∀ a, (β_ (x a) (x a)).hom =
      (v.val.2 a a : ℂ) • 𝟙 _)
    (permutation : ∀ g a, Nonempty ((act D g).obj (x a) ≅ x (K.onDegrees g a))) :
    Nonempty (LinearBraidedEquivalence ℂ (Model K) (EquivariantObject G D)) := by
  obtain ⟨E,he⟩ := (exists_equivalence_on_simples_iff (k := ℂ)
    (x := RibbonModel.line v) (y := x)
    (q := fun a => v.val.2 a a) (r := fun a => v.val.2 a a)
    (line_groupOfSimples v) hx (self_line v) spin_x (MulEquiv.refl H)).mpr (fun _ => rfl)
  let := alongEquivalence G E.equiv
  let := tensorAlong G E.equiv ℂ
  let := braidedAlong G E
  let L : Lift (classes K) := {
    represents := fun g => (represents_iff K g _).mpr fun a =>
      ⟨E.equiv.inverse.mapIso ((act D g).mapIso (he a).some ≪≫ (permutation g a).some ≪≫
        (he (K.onDegrees g a)).some.symm) ≪≫ (E.equiv.unitIso.app _).symm⟩ }
  obtain ⟨J⟩ := Lift.equivariant_congr
    (Lift.isomorphic_of_averaging (identity_averaging K) L (lift K))
  let Q : LinearBraidedEquivalence ℂ (Model K) (EquivariantObject G (RibbonModel v)) := J
  exact ⟨Q.trans (braidedComparison G E)⟩

end IsometricAction
end CatLib.PointedBraiding
