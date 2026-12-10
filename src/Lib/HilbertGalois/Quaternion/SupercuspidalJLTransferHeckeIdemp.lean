module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
import Mathlib.Tactic.Lemma

/-!
# Idempotency, identity-indicator convolution, and linear-combination helpers

Provides:
- `isLocalProductAt_of_isMaximalCompactAt`,
- `quatConvOp_sub_smul`, `indefConvOp_sub_smul`,
- `quatConvOp_grpInd`, `indefConvOp_grpInd`, `awayIntAt_grpInd`,
- `grpConv_supercuspidal_idemp`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

lemma isLocalProductAt_of_isMaximalCompactAt (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (w : New.FinPlace F) (φ : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (hmax : IsMaximalCompactAt D K w φ) : IsLocalProductAt D K w := by
  intro u hu
  obtain ⟨M, hM⟩ := hmax.2 u hu
  have heq : D.evalAt w u = Units.map φ.symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M) := by
    apply Units.ext; apply φ.injective
    have h1 := congrArg Units.val hM.symm
    change φ (D.evalAt w u).1 = _ at h1
    rw [h1]; exact (φ.apply_symm_apply _).symm
  rw [heq]; exact hmax.1 M

lemma quatConvOp_sub_smul (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (f₁ f₂ f_sub : D.QuatAdelic → ℂ) (c : ℂ)
    (hf₁ : IsQuatTestFn D K f₁) (hf₂ : IsQuatTestFn D K f₂)
    (hsub : ∀ u, f_sub u = f₁ u - c * f₂ u) (g : DefiniteQuatFn D w) :
    quatConvOp D w K f_sub g = quatConvOp D w K f₁ g - c • quatConvOp D w K f₂ g := by
  let S : Finset (D.QuatAdelic ⧸ K) := hf₁.2.2.toFinset ∪ hf₂.2.2.toFinset
  have h1 : ∀ q ∉ S, f₁ q.out = 0 := fun q hq ↦ by
    by_contra h0; exact hq (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h0))
  have h2 : ∀ q ∉ S, f₂ q.out = 0 := fun q hq ↦ by
    by_contra h0; exact hq (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h0))
  ext x idx
  simp only [quatConvOp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := S) (fun q hq ↦ by simp [hsub, h1 q hq, h2 q hq]),
    tsum_eq_sum (s := S) (fun q hq ↦ by simp [h1 q hq]),
    tsum_eq_sum (s := S) (fun q hq ↦ by simp [h2 q hq])]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsub, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

lemma indefConvOp_sub_smul (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (f₁ f₂ f_sub : D.QuatAdelic → ℂ) (c : ℂ)
    (hf₁ : IsQuatTestFn D K f₁) (hf₂ : IsQuatTestFn D K f₂)
    (hsub : ∀ u, f_sub u = f₁ u - c * f₂ u) (f : IndefQuatFn D τ₀ w) :
    indefConvOp D τ₀ w K f_sub f =
      indefConvOp D τ₀ w K f₁ f - c • indefConvOp D τ₀ w K f₂ f := by
  let S : Finset (D.QuatAdelic ⧸ K) := hf₁.2.2.toFinset ∪ hf₂.2.2.toFinset
  have h1 : ∀ q ∉ S, f₁ q.out = 0 := fun q hq ↦ by
    by_contra h0; exact hq (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h0))
  have h2 : ∀ q ∉ S, f₂ q.out = 0 := fun q hq ↦ by
    by_contra h0; exact hq (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h0))
  ext z g idx
  simp only [indefConvOp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := S) (fun q hq ↦ by simp [hsub, h1 q hq, h2 q hq]),
    tsum_eq_sum (s := S) (fun q hq ↦ by simp [h1 q hq]),
    tsum_eq_sum (s := S) (fun q hq ↦ by simp [h2 q hq])]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsub, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

lemma quatConvOp_grpInd (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {g : DefiniteQuatFn D w} (hg_inv : ∀ u ∈ K, ∀ x, g (x * u) = g x) :
    quatConvOp D w K (grpInd K) g = g := by
  ext x idx
  let oneQ : D.QuatAdelic ⧸ K := QuotientGroup.mk 1
  have h1 : oneQ.out ∈ K := by
    have he := QuotientGroup.out_eq' oneQ
    change QuotientGroup.mk oneQ.out = QuotientGroup.mk (1 : D.QuatAdelic) at he
    simpa using K.inv_mem (QuotientGroup.eq.mp he)
  have hts : (∑' q : D.QuatAdelic ⧸ K, grpInd K q.out • g (x * q.out)) =
      grpInd K oneQ.out • g (x * oneQ.out) :=
    tsum_eq_single oneQ fun q hq ↦ by
      have hn : q.out ∉ K := fun hm ↦ hq <| by
        rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.mpr (by simpa using hm)
      simp [grpInd, hn]
  rw [quatConvOp, hts]; simp only [grpInd, h1, ↓reduceIte, one_smul, hg_inv _ h1 x]

lemma indefConvOp_grpInd (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) {f : IndefQuatFn D τ₀ w}
    (hf_inv : ∀ u ∈ K, ∀ z g, f z (g * u) = f z g) :
    indefConvOp D τ₀ w K (grpInd K) f = f := by
  ext z g idx
  let oneQ : D.QuatAdelic ⧸ K := QuotientGroup.mk 1
  have h1 : oneQ.out ∈ K := by
    have he := QuotientGroup.out_eq' oneQ
    change QuotientGroup.mk oneQ.out = QuotientGroup.mk (1 : D.QuatAdelic) at he
    simpa using K.inv_mem (QuotientGroup.eq.mp he)
  have hts : (∑' q : D.QuatAdelic ⧸ K, grpInd K q.out • f z (g * q.out)) =
      grpInd K oneQ.out • f z (g * oneQ.out) :=
    tsum_eq_single oneQ fun q hq ↦ by
      have hn : q.out ∉ K := fun hm ↦ hq <| by
        rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.mpr (by simpa using hm)
      simp [grpInd, hn]
  rw [indefConvOp, hts]; simp only [grpInd, h1, ↓reduceIte, one_smul, hf_inv _ h1 z g]

lemma awayIntAt_grpInd {D : QuatAlg F} {v₀ q : New.FinPlace F}
    {φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K₀ : Subgroup D.QuatAdelic} (hmax_q : IsMaximalCompactAt D K₀ q (φ q))
    (x : quatAwaySubgroup D v₀) (hx : grpInd (K_away_inf D v₀ K₀) x ≠ 0) :
    AwayIntAt D v₀ φ q x := by
  have hmem : x ∈ K_away_inf D v₀ K₀ := by_contra fun hn ↦ hx (by simp [grpInd, hn])
  obtain ⟨M, hM⟩ := hmax_q.2 x.1 hmem
  rw [AwayIntAt, ← hM]
  exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩

lemma grpConv_supercuspidal_idemp {D : QuatAlg F} {𝒪 : D.QuatOrder} {v₀ : New.FinPlace F}
    {ω : (New.LocInt v₀)ˣ →* ℂˣ} {m : ℕ} {c_idemp : ℂ}
    {f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ} {f_Div : (D.atFinPlace v₀)ˣ → ℂ}
    (hpair : IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div) :
    grpConv (New.localCongruence (Fin 2) v₀ m) (c_idemp • f_GL2) (c_idemp • f_GL2) =
      c_idemp • f_GL2 := by
  let J₂ := New.localCongruence (Fin 2) v₀ m
  let K_int := New.localIntGL (Fin 2) v₀
  let J_sub := J₂.subgroupOf K_int
  let toQ : K_int ⧸ J_sub → GL (Fin 2) (New.LocField v₀) ⧸ J₂ :=
    Quotient.lift (fun x : K_int ↦ QuotientGroup.mk x.1) fun a b hab ↦
      QuotientGroup.eq.mpr (by simpa [J_sub, Subgroup.mem_subgroupOf, QuotientGroup.leftRel_apply] using hab)
  have htoQ_inj : Function.Injective toQ := by
    intro a b hab
    rcases Quotient.exists_rep a with ⟨a, rfl⟩
    rcases Quotient.exists_rep b with ⟨b, rfl⟩
    change QuotientGroup.mk a.1 = QuotientGroup.mk b.1 at hab
    exact Quotient.sound (by
      simpa [J_sub, Subgroup.mem_subgroupOf, QuotientGroup.leftRel_apply] using
        QuotientGroup.eq.mp hab)
  ext g
  simp only [grpConv, Pi.smul_apply, smul_eq_mul]
  have h_term (r : K_int ⧸ J_sub) :
      (c_idemp * f_GL2 (toQ r).out) * (c_idemp * f_GL2 ((toQ r).out⁻¹ * g)) =
        c_idemp * (c_idemp * (f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g))) := by
    have hq_eq : toQ r = QuotientGroup.mk r.out.1 := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J₂ r.out.1
    have hu' : (toQ r).out = r.out.1 * u := hq_eq ▸ hu
    rw [hu', (hpair.biinv_gl2 u.1 u.2 _).2, _root_.mul_inv_rev, mul_assoc u.1⁻¹ _ g,
      (hpair.biinv_gl2 u.1⁻¹ (J₂.inv_mem u.2) _).1]; ring
  have h_out : ∀ q : GL (Fin 2) (New.LocField v₀) ⧸ J₂, q ∉ Set.range toQ →
      (c_idemp * f_GL2 q.out) * (c_idemp * f_GL2 (q.out⁻¹ * g)) = 0 := fun q hq ↦ by
    have hnq : q.out ∉ K_int := fun hm ↦ hq ⟨QuotientGroup.mk ⟨q.out, hm⟩, QuotientGroup.out_eq' q⟩
    have hf0 : f_GL2 q.out = 0 := by_contra fun hn ↦ hnq (hpair.supp_gl2 _ hn)
    simp [hf0]
  rw [← Function.Injective.tsum_eq htoQ_inj (fun q hq ↦ by_contra fun hn ↦ hq (h_out q hn))]
  simp_rw [h_term]; rw [tsum_mul_left, tsum_mul_left]
  dsimp only [K_int, J_sub, J₂]; rw [hpair.idemp_gl2 g]

end Lib.HilbertGalois.SJL