/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:12:14 +08:00
-/
import integrations.gln.Density
import integrations.gln.ConstantField
import CatLib.FusionCategory.Frobenius.ProcyclicFrobenius
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

/-! # Recovering the arithmetic degree at missing places

Chebotarev determines the projection to the profinite integers, even
on inertia and Frobenius at the omitted places. It suffices to check
degrees on the listed points. We use the actions on finite extensions
of the field of constants to compare the degrees modulo each index.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory FunctionFieldLFunctionRoots
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem commute_proInt (x y : ProInt) : Commute x y := by
  have gen (z : ProInt) : Commute External.Companion.frobenius z :=
    proInt_induction (C := fun t => Commute External.Companion.frobenius t)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
      (Commute.one_right _) (fun _ _ a b => a.mul_right b) (fun _ h => h.inv_right)
      (Commute.refl _) z
  exact proInt_induction (C := fun t => Commute t y)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    (Commute.one_left _) (fun _ _ a b => a.mul_left b) (fun _ h => h.inv_left) (gen y) x

theorem conj_proInt {A : Type} [Group A] (d : A →* ProInt) {x y : A} (h : IsConj x y) :
    d x = d y := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,map_inv,(commute_proInt (d u) (d x)).eq,mul_inv_cancel_right]

variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  {t : ℕ} [Fact t.Prime] [CharP k t] {g : GK K} {v : P k K}

include t in
theorem card_at (global : B.IsFunField k K) {w : ValuationSubring (Cl K)} (e : below w = v.val) :
    Nat.card (IsLocalRing.ResidueField (below w)) = (Nat.card k)^v.deg := by
  rw [e]
  exact card_residueField_eq_card_pow_deg (Fact.out : t.Prime) global v

theorem constants_at (global : B.IsFunField k K) {w : ValuationSubring (Cl K)}
    (e : below w = v.val) (fr : FrobAt g w) :
    ∀ x ∈ kSet (K := K) t, g x = x ^ ((Nat.card k)^v.deg) := by
  have : CharP (Cl K) t := charP_algClosure_of_algebra (ka := k) t
  let := Fintype.ofFinite k
  obtain ⟨a,_,hz⟩ := FiniteField.card k t
  have card := Nat.card_eq_fintype_card.trans hz
  have size := card_at (t := t) global e
  rw [card,← pow_mul] at size ⊢
  have pos := place_deg_pos_of_isFunField (Fact.out : t.Prime) global v
  have f : Fr t g w (a.val * v.deg) := by
    refine ⟨Nat.mul_pos a.pos pos,fr.1,fun x hx => ?_⟩
    rw [← size]
    exact fr.2 x hx
  exact fun _ hx => frobenius_eq_pow_on_kSet t f hx

/-- The convention here is arithmetic Frobenius. -/
def Degrees (k : Type) [Field k] [Finite k] [Algebra k K] (t : ℕ) (d : GK K →* ProInt) : Prop :=
  ∀ (g : GK K) (n : ℕ), (∀ x ∈ kSet (K := K) t, g x = x ^ ((Nat.card k)^n)) →
    d g = External.Companion.frobenius ^ n

theorem degrees (global : B.IsFunField k K) {d : GK K →* ProInt} (c : Continuous d)
    (Z : Finset (P k K)) (atPlace : ∀ v ∉ Z, ∀ w, below w = v.val → ∀ g,
      FrobAt g w → d g = External.Companion.frobenius ^ v.deg) :
    Degrees k t d := by
  intro g n hg
  let a := External.Companion.frobenius
  have dense : Dense {h : GK K | ∃ m : ℕ, d h = a^m ∧
      ∀ x ∈ kSet (K := K) t, h x = x ^ ((Nat.card k)^m)} :=
    dense_setOf_of_forall_frobAt global _ Z.finite_toSet fun v hv w hw h fr =>
      ⟨_,atPlace v hv w hw h fr,constants_at global hw fr⟩
  by_contra bad
  have one : (1 : ProInt) ∈ ({(d g)⁻¹ * a^n} : Set ProInt)ᶜ := by
    exact fun h => bad (inv_mul_eq_one.mp (mem_singleton_iff.mp h).symm)
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl one
  let π := QuotientGroup.mk' N.toSubgroup
  let f := orderOf (π a)
  have hf : 0 < f := orderOf_pos _
  let S := (absDegE k (Cl K) f : Set (Cl K))
  have : Finite S := absDegE_finite k (Cl K) hf
  have hI : ∀ x ∈ S, IsIntegral K x := fun x _ => Algebra.IsIntegral.isIntegral x
  have := IntermediateField.finiteDimensional_adjoin hI
  let H := IntermediateField.adjoin K S
  obtain ⟨h,⟨hx,hy⟩,m,hm,kc⟩ := dense.inter_open_nonempty
    ({h : GK K | (d g)⁻¹ * d h ∈ N} ∩ {h : GK K | g⁻¹ * h ∈ H.fixingSubgroup})
    ((N.isOpen.preimage (continuous_const.mul c)).inter
      ((IntermediateField.fixingSubgroup_isOpen H).preimage (continuous_const.mul continuous_id)))
    ⟨g,by simp⟩
  have diff : galoisDegreeMod k K hf h = Multiplicative.ofAdd (n : ZMod f) ∧
      galoisDegreeMod k K hf h = Multiplicative.ofAdd (m : ZMod f) := by
    let := Fintype.ofFinite k
    obtain ⟨r,_,e⟩ := FiniteField.card k t
    have ks (x : Cl K) (u : x ^ ((Nat.card k)^f) = x) : x ∈ kSet (K := K) t :=
      ⟨r.val*f,Nat.mul_pos r.pos hf,by rwa [Nat.card_eq_fintype_card,e,← pow_mul] at u⟩
    refine ⟨galoisDegreeMod_eq_ofAdd k K hf h n ?_,
      galoisDegreeMod_eq_ofAdd k K hf h m (fun x u => kc x (ks x u))⟩
    intro x u
    have eq := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hy x
      (IntermediateField.subset_adjoin K S (show x ∈ S from (absDegE_mem _ _).mpr u))
    change g.symm (h x) = x at eq
    rw [← hg x (ks x u),← g.apply_symm_apply (h x),eq]
  have mod_eq : n % f = m % f := by
    have : NeZero f := ⟨hf.ne'⟩
    simpa only [toAdd_ofAdd,ZMod.val_natCast] using
      congrArg (fun z => (Multiplicative.toAdd z).val) (diff.1.symm.trans diff.2)
  refine sub (a := (d g)⁻¹ * a^n) ?_ rfl
  change (d g)⁻¹ * d h ∈ N.toSubgroup at hx
  rw [← QuotientGroup.eq_one_iff] at hx
  change π ((d g)⁻¹ * d h) = 1 at hx
  change (d g)⁻¹ * a^n ∈ N.toSubgroup
  rw [← QuotientGroup.eq_one_iff]
  change π ((d g)⁻¹ * a^n) = 1
  rw [map_mul,map_pow,← pow_mod_orderOf]
  change π _ * π a ^ (n % f) = 1
  rw [mod_eq,pow_mod_orderOf,← map_pow,← hm,← map_mul]
  exact hx

end CatLib.Frobenius.Gln
