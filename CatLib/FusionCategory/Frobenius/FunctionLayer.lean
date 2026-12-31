/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:35:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FunctionDomains
public import CatLib.FusionCategory.Frobenius.OrderedRefinement

/-! # The lifted ring inside the functions of a connected refinement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

def motion : M.U →* RingAut C(M.Z,ℂ) :=
  let _ := M.cover.toContinuousConstSMul
  translate _ _

theorem action_vars (g : M.U) : ∃ τ : colorPerm w, ∀ i,
    M.motion g (variableAt M.base i) = variableAt M.base (τ.val i) := by
  obtain ⟨τ,h⟩ := M.permutes g
  refine ⟨τ,fun i => ContinuousMap.ext fun z => ?_⟩
  have a := h (g⁻¹ • z) i
  rw [smul_inv_smul] at a
  exact a.symm

theorem stable : Stable M.motion (functions M.base) := by
  let _ := M.cover.toContinuousConstSMul
  apply stable_closure
  intro g
  obtain ⟨τ,h⟩ := M.action_vars g
  exact fun _ a => preserves_base M.base g τ h a

theorem faithful (L : PointModel M.base) : Injective M.stable.action := by
  let _ := functionConstants M.base
  intro g h e
  obtain ⟨z⟩ := (inferInstance : Nonempty M.Z)
  have t : g⁻¹ • z = h⁻¹ • z :=
    L.points.1 (AlgHom.ext (fun a =>
      congrArg (fun b : functions M.base => b.val z) (RingEquiv.congr_fun e a)))
  exact inv_injective (M.cover.isCancelSMul.right_cancel _ _ _ t)

def push : S' →+* C(M.Z,ℂ) :=
  let _ := scalarTower P.params P.layer.le
  { toFun s := ⟨fun z => (M.proj z).hom s,(Point.continuous s).comp M.proj.continuous⟩
    map_zero' := ContinuousMap.ext fun z => map_zero (M.proj z).hom
    map_one' := ContinuousMap.ext fun z => map_one (M.proj z).hom
    map_mul' x y := ContinuousMap.ext fun z => map_mul (M.proj z).hom x y
    map_add' x y := ContinuousMap.ext fun z => map_add (M.proj z).hom x y }

theorem push_move (g : M.U) (s : S') :
    M.motion g (M.push s) = M.push ((M.a g).val s) := by
  let _ := scalarTower P.params P.layer.le
  refine ContinuousMap.ext fun z => ?_
  have a := M.equivariant g (g⁻¹ • z) s
  rw [smul_inv_smul] at a
  exact a.symm

def basePush := M.push.comp (Subring.inclusion P.layer.le)

theorem push_var (i) : M.push (P.var i) = variableAt M.base i := rfl

theorem push_constant (b : B) :
    let _ := scalarTower P.params P.layer.le
    M.push (algebraMap B _ b) = algebraMap ℂ _ (algebraMap B ℂ b) := by
  intro _
  exact ContinuousMap.ext fun z => (M.proj z).hom.commutes b

theorem push_eval (b : MvPolynomial (Fin n) B) :
    M.basePush (P.params.map b) =
      eval₂Hom ((algebraMap ℂ _).comp (algebraMap B ℂ)) (variableAt M.base) b := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [P.params.constant,eval₂Hom_C]; exact M.push_constant c
  | add f g a b => rw [map_add,map_add,map_add,a,b]
  | mul_X f i h => rw [map_mul,map_mul,map_mul,h,eval₂Hom_X',P.params.variable_map]; rfl

theorem base_mem {A : Subring C(M.Z,ℂ)}
    (sc : ∀ b : B, algebraMap ℂ _ (algebraMap B ℂ b) ∈ A)
    (vr : ∀ i, variableAt M.base i ∈ A)
    (unit : ∃ u ∈ A, u * (∏ b : Form n, form (variableAt M.base) b) = 1)
    (d : O) : M.basePush d ∈ A := by
  obtain ⟨i,a,ea⟩ := P.params.frac d
  obtain ⟨u,hu,he⟩ := unit
  have eq : u * M.basePush (P.params.map (product n B)) = 1 := by
    rwa [M.push_eval,product_eval]
  suffices u ^ i * M.basePush (P.params.map a) ∈ A by
    rwa [← ea,map_mul,map_pow,mul_left_comm,← mul_pow,eq,one_pow,mul_one] at this
  apply A.mul_mem (A.pow_mem hu _)
  rw [M.push_eval]
  exact poly_le (e := (algebraMap ℂ _).comp (algebraMap B ℂ)) sc vr ⟨a,rfl⟩

theorem push_integral {L : Type} [CommRing L] (ψ : C(M.Z,ℂ) →+* L)
    {T : Subring L} (sc : ∀ b : B, ψ (algebraMap ℂ _ (algebraMap B ℂ b)) ∈ T)
    (vr : ∀ i, ψ (variableAt M.base i) ∈ T)
    (unit : ∃ u : C(M.Z,ℂ), ψ u ∈ T ∧ u * (∏ b : Form n, form (variableAt M.base) b) = 1)
    (s : S') : IsIntegral T (ψ (M.push s)) := by
  let π := (ψ.comp M.basePush).codRestrict T
    (M.base_mem (A := T.comap ψ) sc vr unit)
  have h : (Subring.inclusion P.layer.le).IsIntegralElem s :=
    RingHom.IsIntegralElem.of_map (g := S'.subtype) S'.subtype_injective (P.layer.integral _ s.2)
  exact RingHom.IsIntegralElem.of_comp (f := π) (g := T.subtype) (h.map (ψ.comp M.push))

def invProduct (q : C(M.Z,Space n)) := ∏ b : Form n, ((formUnits q b)⁻¹).val

theorem inv_prod :
    M.invProduct M.base * (∏ b : Form n, form (variableAt M.base) b) = 1 := by
  rw [invProduct,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun b _ => (formUnits M.base b).inv_val

theorem push_mem (hn : 0 < n) (s : S') : M.push s ∈ functions M.base := by
  exact M.push_integral (RingHom.id _) (T := baseFunctions M.base)
    (fun _ => constant_base _ _) (fun i => (coordinates M.base hn M.ordered_cover.surjective).le
      (poly_coord _ _ i)) ⟨_,Subring.prod_mem _ (fun d _ =>
        inverse (c := formUnits M.base) (fun _ => rfl) (algebraMap ℂ _) d),M.inv_prod⟩ s

def layerMap (hn : 0 < n) : S' →+* functions M.base := M.push.codRestrict _ (M.push_mem hn)

theorem restrict_layer (hn : 0 < n) (g : M.U) (s : S') :
    M.stable.action g (M.layerMap hn s) = M.layerMap hn ((M.a g).val s) :=
  Subtype.ext (M.push_move _ _)

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
