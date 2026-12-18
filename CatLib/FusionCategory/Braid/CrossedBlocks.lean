/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:20:44 +08:00
-/
module

public import CatLib.FusionCategory.Braid.NeutralPermutation
public import CatLib.FusionCategory.Braid.TransportLabels

/-! # Monodromy blocks from the two central lifts -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open DiagonalBraid
set_option maxHeartbeats 680000
local notation "D" => γ.Component 1
set_option quotPrecheck false
local notation "U" => (γ.component k C 1).ι
variable {A : Type u} [CommGroup A] [Finite A]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem reverse_scalar {X : C} (a : X ≅ X) (f : X ⟶ X) {r : kˣ}
    (h : f ≫ a.hom ≫ a.hom = (r : k) • f) :
    f ≫ a.inv ≫ a.inv = (↑(r⁻¹) : k) • f := by
  apply (cancel_mono (a.hom ≫ a.hom)).mp
  rw [Linear.smul_comp,h,smul_smul,Units.inv_mul,one_smul]
  simp

/-- On the positive lift every projector is fixed. On the negative
lift they move by the inverse permutation of the translated simples. -/
theorem crossed_blocks [CharZero k] (Y : EquivariantObject G C)
    (hy : γ.component k C 1 Y.obj)
    (full : ∀ i : SimpleClass (γ.Component 1),
      ∃ f : i.rep ⟶ (⟨Y.obj,hy⟩ : γ.Component 1), f ≠ 0)
    (L : letI := B.neutralBraidedFusion; Labels k (γ.Component 1) A) :
    Nonempty (Blocks γ (A × A)) := by
  let := B.neutralBraidedFusion
  let X : γ.Component 1 := ⟨Y.obj,hy⟩
  let p (i : A) := (L.p X i).hom
  have nz (i : A) : p i ≠ 0 :=
    fun h => L.nz X i (full _) ((γ.component k C 1).hom_ext h)
  have idem (i : A) : p i ≫ p i = p i := congrArg (fun f => f.hom) (L.idem X i)
  have orth (i j : A) (h : i ≠ j) : p i ≫ p j = 0 :=
    congrArg (fun f => f.hom) (L.orth X i j h)
  have pos (i j : A) : (p i ⊗ₘ p j) ≫ (B.neutralIso hy Y.obj).hom ≫
      (B.neutralIso hy Y.obj).hom = (L.b i j : k) • (p i ⊗ₘ p j) := by
    have v := L.value X i j
    unfold Value at v
    exact congrArg (fun f => f.hom) v
  let P : Blocks γ A := {
    Y := B.positive hy, neutral := hy, p := p, nz := nz, idem := idem, orth := orth
    perm := fun _ => MulEquiv.refl A
    one := fun _ => rfl
    move := fun _ i => B.neutralIso_left hy hy (p i) _
    b := L.b, sep := L.sep, eigen := pos }
  choose t ht using fun g => B.permutation L.e g L.mul
  have unit (i : A) : (t 1).symm i = i := by
    apply (t 1).injective
    rw [MulEquiv.apply_symm_apply]
    exact eq_of_iso L.e (((oneIso G C).app _).symm ≪≫ (ht 1 i).some)
  have move (g : G) (i : A) : (Y.u g).hom ≫ p i =
      (act C g).map (p ((t g).symm i)) ≫ (Y.u g).hom := by
    have h := L.transport ((U) ⋙ act C g) (U) (t g) (ht g) X (Y.u g).hom ((t g).symm i)
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  have ex : B.exchange Y.obj Y = B.neutralIso hy Y.obj := Iso.ext (B.exchange_neutral hy Y)
  let N : Blocks γ A := {
    Y := B.negative Y, neutral := hy, p := p, nz := nz, idem := idem, orth := orth
    perm := fun g => (t g).symm
    one := unit
    move := fun hx i => B.negative_move Y hx (move _ i)
    b := L.b⁻¹
    sep := fun i j h => L.sep _ _ fun l => inv_injective (h l)
    eigen := fun i j => reverse_scalar (B.exchange Y.obj Y) _ (by rw [ex]; exact pos i j) }
  refine ⟨P.tensor N ?_⟩
  apply Center.ext
  apply (γ.component k C 1).hom_ext
  change (B.neutralIso hy Y.obj).hom ≫ (B.exchange Y.obj Y).inv = 𝟙 _
  rw [ex,Iso.hom_inv_id]

end CatLib.CrossedBraiding
