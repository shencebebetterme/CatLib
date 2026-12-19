/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:00:30 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.FiberProduct
public import CatLib.TwoCategory.Pointed.Rep.Lines

/-! # The fiber product cocycle of a family of homogeneous products -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 700000
universe u
variable {k G B K : Type u} [Field k] [Group G] [Group B] [Group K]
  {π : G →* K} {q : B →* K} {ω : G → G → G → kˣ} {θ : B → B → B → kˣ}
  {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
set_option backward.isDefEq.respectTransparency false

theorem scalar_relation {L M N P Q R X Y Z U V W : C}
    (l : P ⟶ L ⊗ M) (m : Q ⟶ M ⊗ N) (n : R ⟶ P ⊗ N) (o : R ⟶ L ⊗ Q)
    (a : X ⊗ Y ⟶ U) (b : Y ⊗ Z ⟶ V) (c : U ⊗ Z ⟶ W) (d : X ⊗ V ⟶ W)
    (x : L ⟶ X) (y : M ⟶ Y) (z : N ⟶ Z) (p : P ⟶ U) (r : Q ⟶ V) (w : R ⟶ W)
    {i j s t e f : k} (hw : w ≠ 0)
    (hl : n ≫ l ▷ N ≫ (α_ L M N).hom = e • (o ≫ L ◁ m))
    (ha : (α_ X Y Z).hom ≫ X ◁ b ≫ d = f • (a ▷ Z ≫ c))
    (hi : l ≫ (x ⊗ₘ y) ≫ a = i • p) (hj : m ≫ (y ⊗ₘ z) ≫ b = j • r)
    (hs : n ≫ (p ⊗ₘ z) ≫ c = s • w) (ht : o ≫ (x ⊗ₘ r) ≫ d = t • w) :
    j * t * e = f * (s * i) := by
  have h := congrArg (fun h => h ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ X ◁ b ≫ d) hl
  rw [assoc,assoc,← associator_naturality_assoc,ha,Linear.comp_smul,
    Linear.comp_smul,Linear.comp_smul,tensorHom_comp_whiskerRight_assoc,
    whiskerRight_comp_tensorHom_assoc,hi,Linear.smul_comp,assoc,
    tensorHom_comp_whiskerLeft_assoc,whiskerLeft_comp_tensorHom_assoc,hj] at h
  have hi' : ((i • p) ⊗ₘ z) = i • (p ⊗ₘ z) := by
    rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,Linear.smul_comp]
  have hj' : (x ⊗ₘ (j • r)) = j • (x ⊗ₘ r) := by
    rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,MonoidalLinear.whiskerLeft_smul,Linear.comp_smul]
  rw [hi',hj',Linear.smul_comp,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,hs,ht] at h
  apply smul_left_injective k hw
  simpa only [smul_smul,mul_assoc,mul_comm,mul_left_comm] using h.symm


open TwoCategory.Pointed

/-- Homogeneous generators with nonvanishing pairwise products. -/
structure Generators (π : G →* K) (q : B →* K) (h : IsAssociatorCocycle ω)
    (X : B → TwistedGradedVec ω h)
    (m : ∀ b c : B, {d : B} → b*c = d → (X b ⊗ X c ⟶ X d)) where
  v : ∀ b g, basis h g ⟶ X b
  nz : ∀ b g, π g = q b → v b g ≠ 0
  factor : ∀ b g c i, π g = q b → π i = q c → ∃ r : kˣ,
    vertex h g i rfl ≫ (v b g ⊗ₘ v c i) ≫ m b c rfl = (r : k) • v (b*c) (g*i)

namespace Generators
variable {h : IsAssociatorCocycle ω} {X : B → TwistedGradedVec ω h}
    {m : ∀ b c : B, {d : B} → b*c = d → (X b ⊗ X c ⟶ X d)}
    (F : Generators π q h X m)

def coeff (b : B) (g : G) (c : B) (i : G) : kˣ :=
  if e : π g = q b ∧ π i = q c then (F.factor b g c i e.1 e.2).choose else 1

theorem coeff_spec {b c d : B} {g i j : G} (hb : π g = q b) (hc : π i = q c)
    (p : b*c = d) (l : g*i = j) :
    vertex h g i l ≫ (F.v b g ⊗ₘ F.v c i) ≫ m b c p = (F.coeff b g c i : k) • F.v d j := by
  subst d j
  rw [coeff,dite_eq_left (And.intro hb hc)]
  exact (F.factor b g c i hb hc).choose_spec

def fiber (ha : ∀ b c d,
    (α_ (X b) (X c) (X d)).hom ≫ X b ◁ m c d rfl ≫ m b (c*d) (mul_assoc b c d).symm =
      (θ b c d : k) • (m b c rfl ▷ X d ≫ m (b*c) d rfl)) :
    Fiber π q ω θ where
  val := F.coeff
  law b c d g i j hb hc hd := by
    apply Units.ext
    exact scalar_relation _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (F.nz (b*c*d) (g*i*j) (by simp only [map_mul,hb,hc,hd]))
      (vertex_assoc h g i j) (ha b c d)
      (F.coeff_spec hb hc rfl rfl) (F.coeff_spec hc hd rfl rfl)
      (F.coeff_spec (by rw [map_mul,hb,hc,map_mul]) hd rfl rfl)
      (F.coeff_spec hb (by rw [map_mul,hc,hd,map_mul]) (mul_assoc b c d).symm
        (mul_assoc g i j).symm)
end Generators

end CatLib.Naidu
