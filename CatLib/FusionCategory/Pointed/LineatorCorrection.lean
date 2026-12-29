/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:20:37 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TensorDefectRatio
public import CatLib.TensorCategory.Equivariantization.LineatorCocycle
import CatLib.TensorCategory.Extension.CardPower

/-! # Correcting a family of monoidal lineators on a pointed source

The obstruction to the multiplication equation takes values in the
character group of the simple labels. Inverting the indices converts
the right action into the usual left action for twisted cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.Lineator
open CategoryTheory MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {k G H : Type*} [Field k] [Group G] [Group H] (ρ : G →* MulAut H)

/-- The dual action on characters is pullback along the inverse. -/
def characters (k : Type*) [Field k] : G →* MulAut (H →* kˣ) :=
  MonoidHom.mk' (fun g => {
    toFun f := f.comp (ρ g⁻¹).toMonoidHom
    invFun f := f.comp (ρ g).toMonoidHom
    left_inv f := by ext a; simp
    right_inv f := by ext a; simp
    map_mul' f j := by ext; rfl }) (by
      intro g h
      apply MulEquiv.ext
      intro f
      apply MonoidHom.ext
      intro a
      change f (ρ (g*h)⁻¹ a) = f (ρ h⁻¹ (ρ g⁻¹ a))
      rw [mul_inv_rev,map_mul,MulAut.mul_apply])

variable [Fintype G]

private theorem correction (c : G → G → (H →* kˣ))
    (p : ∀ g h t a, c g h (ρ t a) * c (g*h) t a = c h t a * c g (h*t) a)
    (power : ∃ n : ℕ, ∀ χ : H →* kˣ, (χ ^ Fintype.card G) ^ n = χ) :
    ∃ s : G → (H →* kˣ), ∀ g h a, s h a * s g (ρ h a) * c g h a = s (g*h) a := by
  let j (g h : G) := c h⁻¹ g⁻¹
  have hj : IsTwistedTwoCocycle (characters ρ k) j := by
    intro a b d
    apply MonoidHom.ext
    intro x
    change c d⁻¹ (a*b)⁻¹ x * c b⁻¹ a⁻¹ x = c d⁻¹ b⁻¹ (ρ a⁻¹ x) * c (b*d)⁻¹ a⁻¹ x
    rw [mul_inv_rev,mul_inv_rev,p,mul_comm]
  obtain ⟨s,hs⟩ := hj.gauge_of_card_pow power
  refine ⟨fun g => (s g⁻¹)⁻¹,fun g h a => ?_⟩
  have e := DFunLike.congr_fun (hs h⁻¹ g⁻¹) a
  change c g⁻¹⁻¹ h⁻¹⁻¹ a * s (h⁻¹*g⁻¹) a = s g⁻¹ (ρ h⁻¹⁻¹ a) * s h⁻¹ a at e
  rw [inv_inv,inv_inv] at e
  change (s h⁻¹ a)⁻¹ * (s g⁻¹ (ρ h a))⁻¹ * c g h a = (s (g*h)⁻¹ a)⁻¹
  rw [mul_inv_rev,← mul_inv_rev,← e,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

variable {C D : Type*} [Category* C] [Category* D] [IsAlgClosed k]
    [FusionCategory k C] [FusionCategory k D]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {x : H → C} (hx : IsGroupOfSimples x)
    (move : ∀ g a, Nonempty ((act C g).obj (x a) ≅ x (ρ g a)))
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
    (u : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F) [m : ∀ g, (u g).hom.IsMonoidal]

include hx move m in
theorem coherent_of_card_pow
    (power : ∃ n : ℕ, ∀ χ : H →* kˣ, (χ ^ Fintype.card G) ^ n = χ) :
    ∃ v : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F, (∀ g, (v g).hom.IsMonoidal) ∧
      ∀ g h, successive v g h = direct v g h := by
  let (g : G) : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  let (g : G) : (act D g).Additive := Functor.additive_of_preserves_binary_products _
  let (g h : G) := direct_monoidal u g h
  let (g h : G) := successive_monoidal u g h
  choose c hc using fun g h => hx.character_ratio k (direct u g h) (successive u g h)
  have p (g h t : G) (a : H) : c g h (ρ t a) * c (g*h) t a = c h t a * c g (h*t) a := by
    let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
    let := (((hx.isPointed _ (hx.simple a)).map (act C (g*(h*t)))).map F).simple
    exact cocycle u g h t (x a) (scalar_app_of_iso (hc g h (ρ t a)) (move t a).some)
      (hc (g*h) t a) (hc h t a) (hc g (h*t) a) (id_nonzero _)
  obtain ⟨s,hs⟩ := correction ρ c p power
  choose v vm hv using fun g => hx.monoidal_rescale k (u g) (s g)
  refine ⟨v,vm,fun g h => ?_⟩
  have step (a : H) : (successive v g h).hom.app (x a) = (direct v g h).hom.app (x a) := by
    have w := scalar_app_of_iso (hv g (ρ h a)) (move h a).some
    have eq := hc g h a
    rw [successive_app] at eq
    rw [successive_app,hv,w,Functor.map_smul,Linear.smul_comp,Linear.smul_comp,
      Linear.comp_smul,eq,smul_smul,smul_smul,← Units.val_mul,← Units.val_mul,
      hs,direct_app,direct_app,hv,Linear.comp_smul]
  apply Iso.ext
  ext X
  apply Semisimple.map_ext_simple ((F ⋙ act D h) ⋙ act D g)
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  obtain ⟨a,⟨e⟩⟩ := hx.exists_iso i.rep inferInstance
  rw [(successive v g h).hom.naturality,(direct v g h).hom.naturality]
  have eq : (successive v g h).hom.app i.rep = (direct v g h).hom.app i.rep := by
    apply (cancel_mono ((act C (g*h) ⋙ F).map e.hom)).mp
    rw [← NatTrans.naturality,← NatTrans.naturality,step]
  rw [eq]

end CatLib.CategoricalGroupAction.Lineator
