module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOps
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary lemmas for composite Hecke operator expansions

Provides right-invariance, commutativity at distinct places, list-product deduplication, and
split-place list expansion helpers for `QuatOrbitalCompositeOp`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section CompositeOpAux

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

private lemma decompQuotient_mem_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {g : G} (a b : H₁) :
    (QuotientGroup.mk a : DecompQuotient H₁ H₂ g) = QuotientGroup.mk b ↔ g⁻¹ * ((a : G)⁻¹ * b) * g ∈ H₂ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]; rfl

private lemma finite_decompQuotient {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G} (hopen : IsOpen (L : Set G)) (hcomp : IsCompact (L : Set G)) (g₀ : G) :
    Finite (DecompQuotient L L g₀) := by
  let O : Set G := (fun x : G ↦ g₀⁻¹ * x * g₀) ⁻¹' (L : Set G)
  have hO : IsOpen O := hopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨s, hsL, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
    (fun c _ ↦ hO.preimage (continuous_const_mul c⁻¹)) (fun x hx ↦ Set.mem_biUnion hx (by simp [O]))
  have _ := hs_fin.to_subtype
  refine Finite.of_surjective (fun c : s ↦ QuotientGroup.mk ⟨c.1, hsL c.2⟩) fun q ↦ ?_
  obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp (hs_cov q.out.2)
  exact ⟨⟨c, hc⟩, by rw [← QuotientGroup.out_eq' q, decompQuotient_mem_iff]; exact hmem⟩

omit [NumberField.IsTotallyReal F] in
private lemma quatHeckeOp_eq_sum_decomp {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u)
    (g₀ : GL (Fin 2) (New.LocField u)) [Fintype (DecompQuotient L_u L_u g₀)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    quatHeckeOp (quatLocEmb D u φ_u g₀) K f =
      ∑ q : DecompQuotient L_u L_u g₀, quatRightTranslate (quatLocEmb D u φ_u (q.out * g₀)) f := by
  refine quatHeckeOp_eq_sum_of_local_reps hlev (fun q ↦ ⟨q.out, q.out.2, 1, L_u.one_mem, by simp⟩)
    (fun k hk ↦ ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩)
    (fun q₁ q₂ hq ↦ by rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, decompQuotient_mem_iff]; simpa [mul_assoc] using hq) hf
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • L_u).subgroupOf L_u) ⟨k, hk⟩
  have hout : (QuotientGroup.mk ⟨k, hk⟩ : DecompQuotient L_u L_u g₀).out = k * n := by simpa [Subgroup.coe_mul] using congrArg Subtype.val hn
  have hn' := n.2
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv] at hn'
  rw [show ((QuotientGroup.mk ⟨k, hk⟩ : DecompQuotient L_u L_u g₀).out * g₀)⁻¹ * (k * g₀) = (g₀⁻¹ * (n : GL (Fin 2) (New.LocField u)) * g₀)⁻¹ by rw [hout]; group]
  exact L_u.inv_mem hn'

omit [NumberField.IsTotallyReal F] in
private lemma commute_quatLocEmb_of_evalAt {D : QuatAlg F} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {k_off : D.QuatAdelic} (hk : D.evalAt u k_off = 1) (g' : GL (Fin 2) (New.LocField u)) :
    Commute k_off (quatLocEmb D u φ_u g') := by
  have hev (w : New.FinPlace F) (hw : w ≠ u) (y : (D.atFinPlace u)ˣ) : D.evalAt w (D.singleQuatUnit u y) = 1 :=
    Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele u _ : New.𝔸f F) w = 1; simp [hw])
      (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw])
      (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw]) (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw])
  have hw (w : New.FinPlace F) : D.evalAt w (k_off * quatLocEmb D u φ_u g') = D.evalAt w (quatLocEmb D u φ_u g' * k_off) := by
    by_cases h : w = u
    · subst h; simp [hk]
    · simp [quatLocEmb, hev w h]
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;> (ext1 w; first
    | exact congrArg (fun a : (D.atFinPlace w)ˣ ↦ (a : D.atFinPlace w).re) (hw w)
    | exact congrArg (fun a : (D.atFinPlace w)ˣ ↦ (a : D.atFinPlace w).imI) (hw w)
    | exact congrArg (fun a : (D.atFinPlace w)ˣ ↦ (a : D.atFinPlace w).imJ) (hw w)
    | exact congrArg (fun a : (D.atFinPlace w)ˣ ↦ (a : D.atFinPlace w).imK) (hw w))

omit [NumberField.IsTotallyReal F] in
lemma compositeOpAux_quatHeckeOp_rightInv {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u)
    (hopen : IsOpen (L_u : Set (GL (Fin 2) (New.LocField u)))) (hcomp : IsCompact (L_u : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : GL (Fin 2) (New.LocField u)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : D.QuatAdelic → V) (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    ∀ k ∈ K, ∀ g, quatHeckeOp (quatLocEmb D u φ_u g₀) K f (g * k) = quatHeckeOp (quatLocEmb D u φ_u g₀) K f g := by
  have _ := finite_decompQuotient hopen hcomp g₀
  let _ := Fintype.ofFinite (DecompQuotient L_u L_u g₀)
  intro k hk x; simp_rw [quatHeckeOp_eq_sum_decomp hlev g₀ hf]
  simp only [Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨kl, hkl, k_off, hk_off, hev_off, hk_eq⟩ : ∃ kl ∈ L_u, ∃ k_off ∈ K, D.evalAt u k_off = 1 ∧
      k = k_off * quatLocEmb D u φ_u kl := by
    refine ⟨Units.map φ_u.toMonoidHom (D.evalAt u k), hlev.2 k hk,
      k * (quatLocEmb D u φ_u (Units.map φ_u.toMonoidHom (D.evalAt u k)))⁻¹,
      K.mul_mem hk (K.inv_mem (hlev.1 _ (hlev.2 k hk))), ?_, by simp⟩
    apply (Units.mapEquiv φ_u.toMulEquiv).injective; erw [map_one]
    change Units.map φ_u.toMonoidHom (D.evalAt u (k * (quatLocEmb D u φ_u _)⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, evalAt_quatLocEmb, mul_inv_cancel]
  let fn : DecompQuotient L_u L_u g₀ → DecompQuotient L_u L_u g₀ := fun q ↦ QuotientGroup.mk (⟨kl, hkl⟩ * q.out)
  have hfn_inj : Function.Injective fn := fun q₁ q₂ hq ↦ by
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, decompQuotient_mem_iff] at hq ⊢; simpa [mul_assoc] using hq
  have hfn_surj : Function.Surjective fn := fun q ↦ ⟨QuotientGroup.mk (⟨kl⁻¹, L_u.inv_mem hkl⟩ * q.out), by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • L_u).subgroupOf L_u) (⟨kl⁻¹, L_u.inv_mem hkl⟩ * q.out)
    dsimp only [fn]; rw [hn]
    rw [show (⟨kl, hkl⟩ : L_u) * (⟨kl⁻¹, L_u.inv_mem hkl⟩ * q.out * n) = q.out * n by ext; simp [mul_assoc]]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.mpr
    simp [mul_assoc]⟩
  refine Fintype.sum_bijective fn ⟨hfn_inj, hfn_surj⟩ _ _ fun q ↦ ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • L_u).subgroupOf L_u) (⟨kl, hkl⟩ * q.out)
  have hout : ((fn q).out : GL (Fin 2) (New.LocField u)) = kl * q.out * n := by simpa [fn, Subgroup.coe_mul] using congrArg Subtype.val hn
  have hn' := n.2
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv] at hn'
  have hn_inv : g₀⁻¹ * (n : GL (Fin 2) (New.LocField u))⁻¹ * g₀ ∈ L_u := by
    rw [show g₀⁻¹ * (n : GL (Fin 2) (New.LocField u))⁻¹ * g₀ = (g₀⁻¹ * (n : GL (Fin 2) (New.LocField u)) * g₀)⁻¹ by group]
    exact L_u.inv_mem hn'
  have hmat : kl * (q.out * g₀) = (fn q).out * g₀ * (g₀⁻¹ * (n : GL (Fin 2) (New.LocField u))⁻¹ * g₀) := by rw [hout]; group
  have hprod : x * k * quatLocEmb D u φ_u (q.out * g₀) = x * quatLocEmb D u φ_u ((fn q).out * g₀) *
      (quatLocEmb D u φ_u (g₀⁻¹ * (n : GL (Fin 2) (New.LocField u))⁻¹ * g₀) * k_off) := by
    calc x * k * quatLocEmb D u φ_u (q.out * g₀)
        = x * (k_off * quatLocEmb D u φ_u kl) * quatLocEmb D u φ_u (q.out * g₀) := by rw [hk_eq]
      _ = x * (k_off * quatLocEmb D u φ_u (kl * (q.out * g₀))) := by rw [mul_assoc x, mul_assoc k_off, ← map_mul]
      _ = x * (quatLocEmb D u φ_u (kl * (q.out * g₀)) * k_off) := by rw [(commute_quatLocEmb_of_evalAt hev_off _).eq]
      _ = _ := by rw [hmat, map_mul, mul_assoc _ _ k_off, ← mul_assoc x]
  exact (congrArg f hprod).trans (hf _ (K.mul_mem (hlev.1 _ hn_inv) hk_off) _)

omit [NumberField.IsTotallyReal F] in
lemma compositeOpAux_quatHeckeOp_commute_ne {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (hlev : ∀ u, IsLocalLevelAt D K u (φ u) (K_loc u))
    (hopen : ∀ u, IsOpen (K_loc u : Set (GL (Fin 2) (New.LocField u)))) (hcomp : ∀ u, IsCompact (K_loc u : Set (GL (Fin 2) (New.LocField u))))
    {u₁ u₂ : New.FinPlace F} (hne : u₁ ≠ u₂) (g₁ : GL (Fin 2) (New.LocField u₁)) (g₂ : GL (Fin 2) (New.LocField u₂))
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    quatHeckeOp (quatLocEmb D u₁ (φ u₁) g₁) K (quatHeckeOp (quatLocEmb D u₂ (φ u₂) g₂) K f) =
      quatHeckeOp (quatLocEmb D u₂ (φ u₂) g₂) K (quatHeckeOp (quatLocEmb D u₁ (φ u₁) g₁) K f) := by
  have _ := finite_decompQuotient (hopen u₁) (hcomp u₁) g₁; have _ := finite_decompQuotient (hopen u₂) (hcomp u₂) g₂
  let _ := Fintype.ofFinite (DecompQuotient (K_loc u₁) (K_loc u₁) g₁); let _ := Fintype.ofFinite (DecompQuotient (K_loc u₂) (K_loc u₂) g₂)
  ext1 x
  rw [quatHeckeOp_eq_sum_decomp (hlev u₁) g₁ (compositeOpAux_quatHeckeOp_rightInv (hlev u₂) (hopen u₂) (hcomp u₂) g₂ f hf),
    quatHeckeOp_eq_sum_decomp (hlev u₂) g₂ (compositeOpAux_quatHeckeOp_rightInv (hlev u₁) (hopen u₁) (hcomp u₁) g₁ f hf)]
  simp only [Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [quatHeckeOp_eq_sum_decomp (hlev u₂) g₂ hf, quatHeckeOp_eq_sum_decomp (hlev u₁) g₁ hf]
  simp only [Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ by
    rw [mul_assoc, (quatLocEmb_commute_ne D φ hne (q₁.out * g₁) (q₂.out * g₂)).eq, mul_assoc]

section ListProdHelpers
variable {α G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (K : Subgroup G)

lemma compositeOpAux_list_prod_rightInv (op : α → Module.End ℂ (G → V))
    (hpres : ∀ u f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, op u f (g * k) = op u f g)
    (l : List α) {f : G → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : ∀ k ∈ K, ∀ g, (l.map op).prod f (g * k) = (l.map op).prod f g := by
  induction l with | nil => simpa using hf | cons u l ih => simpa using hpres u _ ih

lemma compositeOpAux_list_prod_eq_of_rightInv (op₁ op₂ : α → Module.End ℂ (G → V))
    (hpres : ∀ u f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, op₂ u f (g * k) = op₂ u f g)
    (l : List α) (heq : ∀ u ∈ l, ∀ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → op₁ u f = op₂ u f)
    {f : G → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : (l.map op₁).prod f = (l.map op₂).prod f := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun x hx ↦ heq x (List.mem_cons_of_mem u hx)), heq u List.mem_cons_self _ (compositeOpAux_list_prod_rightInv K op₂ hpres l hf)]

private lemma pow_rightInv (T : Module.End ℂ (G → V)) (hpres : ∀ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, T f (g * k) = T f g)
    (n : ℕ) {f : G → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : ∀ k ∈ K, ∀ g, (T ^ n) f (g * k) = (T ^ n) f g := by
  induction n with | zero => simpa using hf | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hpres _ ih

private lemma pow_comm_of_rightInv (A B : Module.End ℂ (G → V))
    (hA : ∀ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, A f (g * k) = A f g)
    (hB : ∀ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, B f (g * k) = B f g)
    (hAB : ∀ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → A (B f) = B (A f))
    (m n : ℕ) {f : G → V} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : (A ^ m) ((B ^ n) f) = (B ^ n) ((A ^ m) f) := by
  have hstep : ∀ k (g : G → V), (∀ k' ∈ K, ∀ x, g (x * k') = g x) → A ((B ^ k) g) = (B ^ k) (A g) := fun k ↦ by
    induction k with
    | zero => intro g _; simp
    | succ k ihk => intro g hg; rw [pow_succ', mul_apply_eq_comp, hAB _ (pow_rightInv K B hB k hg), ihk g hg, ← mul_apply_eq_comp, ← pow_succ']
  induction m generalizing f with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ', mul_apply_eq_comp, ihm hf, hstep n _ (pow_rightInv K A hA m hf),
      ← mul_apply_eq_comp A (A ^ m), ← pow_succ']

private lemma list_prod_pow_dedup_aux [DecidableEq α] (op : α → Module.End ℂ (G → V))
    (hpres : ∀ u f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, op u f (g * k) = op u f g)
    (hcomm : ∀ u₁ u₂ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → op u₁ (op u₂ f) = op u₂ (op u₁ f))
    (u : α) (m : ℕ) (f₁ f₂ : α → ℕ) : ∀ {l : List α}, l.Nodup → u ∈ l → (∀ w ∈ l, w ≠ u → f₁ w = f₂ w) → f₁ u = m + f₂ u →
      ∀ {f : G → V}, (∀ k ∈ K, ∀ g, f (g * k) = f g) → (l.map fun w ↦ op w ^ f₁ w).prod f = (op u ^ m) ((l.map fun w ↦ op w ^ f₂ w).prod f)
  | [], _, hu, _, _, _, _ => by simp at hu
  | w :: l, hnodup, hu, hne, hfu, f, hf => by
    obtain ⟨hw_mem, hl_nodup⟩ := List.nodup_cons.mp hnodup
    have hp : ∀ a n (g : G → V), (∀ k ∈ K, ∀ x, g (x * k) = g x) → ∀ k ∈ K, ∀ x, (op a ^ n) g (x * k) = (op a ^ n) g x :=
      fun a n g hg ↦ pow_rightInv K (op a) (hpres a) n hg
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rcases eq_or_ne w u with rfl | hwu
    · rw [compositeOpAux_list_prod_eq_of_rightInv K _ _ (fun x g hg ↦ hp x _ g hg) l
        (fun x hx g _ ↦ by rw [hne x (List.mem_cons_of_mem w hx) (fun h ↦ hw_mem (h ▸ hx))]) hf, hfu, pow_add, mul_apply_eq_comp]
    · rw [list_prod_pow_dedup_aux op hpres hcomm u m f₁ f₂ hl_nodup ((List.mem_cons.mp hu).resolve_left hwu.symm)
        (fun x hx ↦ hne x (List.mem_cons_of_mem w hx)) hfu hf, hne w List.mem_cons_self hwu]
      exact pow_comm_of_rightInv K (op w) (op u) (hpres w) (hpres u) (hcomm w u) _ m (compositeOpAux_list_prod_rightInv K _ (fun x g hg ↦ hp x _ g hg) l hf)

lemma compositeOpAux_list_prod_pow_dedup [DecidableEq α] (op : α → Module.End ℂ (G → V))
    (hpres : ∀ u f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → ∀ k ∈ K, ∀ g, op u f (g * k) = op u f g)
    (hcomm : ∀ u₁ u₂ f, (∀ k ∈ K, ∀ g, f (g * k) = f g) → op u₁ (op u₂ f) = op u₂ (op u₁ f))
    (e : α → ℕ) : ∀ (T : List α) {f : G → V}, (∀ k ∈ K, ∀ g, f (g * k) = f g) →
      (T.map fun u ↦ op u ^ e u).prod f = (T.dedup.map fun u ↦ op u ^ (T.count u * e u)).prod f
  | [], _, _ => rfl
  | u :: T', f, hf => by
    have hp : ∀ a n (g : G → V), (∀ k ∈ K, ∀ x, g (x * k) = g x) → ∀ k ∈ K, ∀ x, (op a ^ n) g (x * k) = (op a ^ n) g x :=
      fun a n g hg ↦ pow_rightInv K (op a) (hpres a) n hg
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [compositeOpAux_list_prod_pow_dedup op hpres hcomm e T' hf]
    by_cases hu : u ∈ T'
    · rw [List.dedup_cons_of_mem hu]
      exact (list_prod_pow_dedup_aux K op hpres hcomm u (e u) (fun w ↦ (u :: T').count w * e w) (fun w ↦ T'.count w * e w)
        (List.nodup_dedup T') (List.mem_dedup.mpr hu) (fun w _ hwu ↦ by rw [List.count_cons_of_ne hwu.symm])
        (by rw [List.count_cons_self, add_mul, one_mul, add_comm]) hf).symm
    · rw [List.dedup_cons_of_notMem hu, List.map_cons, List.prod_cons, mul_apply_eq_comp,
        List.count_cons_self, List.count_eq_zero.mpr hu, zero_add, one_mul]
      congr 1
      exact compositeOpAux_list_prod_eq_of_rightInv K _ _ (fun x g hg ↦ hp x _ g hg) T'.dedup
        (fun w hw g _ ↦ by rw [List.count_cons_of_ne (fun (h : u = w) ↦ hu (List.mem_dedup.mp (h.symm ▸ hw)))]) hf
end ListProdHelpers

lemma compositeOpAux_quatHeckeT_w_q0_eq (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p) (S : TwistedTraceSetup Q p σ w_v hw_v x) {q₀ : New.FinPlace F} {w_q₀ : New.FinPlace L}
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀) (hw_q₀ : w_q₀.below F = q₀)
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : (baseChangeQuat Q.D L).QuatAdelic → V} (hf : ∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) :
    quatHeckeT (baseChangeQuat Q.D L) w_q₀ (baseChangeFinSplit Q.D rfl (Q.φ (w_q₀.below F))) S.K_L f =
      quatHeckeOp (quatLocEmb (baseChangeQuat Q.D L) w_q₀ (baseChangeFinSplit Q.D rfl (Q.φ (w_q₀.below F)))
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (TauCeti.diagGL ![New.uniformizer (w_q₀.below F), 1]))) S.K_L f := by
  let _ := Fintype.ofFinite (New.ResField w_q₀)
  have hK_max := S.maxCompact_off_SL w_q₀ (hq₀_SL w_q₀ hw_q₀).1
  have hbij := (split_place_structure S hp hdeg hσ_ord (hw_q₀ ▸ hq₀_split) (rfl : w_q₀.below F = w_q₀.below F)).2.2.2.1 w_q₀ rfl
  let x₀ : (New.LocField w_q₀)ˣ := Units.map (New.locMap (algebraMap F L) (rfl : w_q₀.below F = w_q₀.below F)).toMonoidHom (New.uniformizer (w_q₀.below F))
  have hx₀ : Valued.v x₀.val = WithZero.exp (-1) := by
    obtain ⟨z, hz⟩ := hbij.2 (New.uniformizer w_q₀).val
    change Valued.v (New.locMap (algebraMap F L) rfl (New.uniformizer (w_q₀.below F)).val) = _
    rw [New.v_locMap_eq_of_isUnit_log (algebraMap F L) (rfl : w_q₀.below F = w_q₀.below F) ⟨z, by rw [hz, New.v_uniformizer]; simp⟩, New.v_uniformizer]
  have hmap_diag : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (TauCeti.diagGL ![New.uniformizer (w_q₀.below F), 1]) = TauCeti.diagGL ![x₀, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x₀]
  let z_u : (New.LocField w_q₀)ˣ := New.uniformizer w_q₀ * x₀⁻¹
  have hz_val : Valued.v z_u.val = 1 := by simp [z_u, hx₀, New.v_uniformizer, ← WithZero.exp_add]
  have hz_mem : TauCeti.diagGL ![z_u, 1] ∈ locMaxCompact w_q₀ := mem_locMaxCompact_of_entries _ (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hz_val.le]) (by simp [hz_val])
  have hdiag_eq : TauCeti.diagGL ![New.uniformizer w_q₀, 1] = TauCeti.diagGL ![z_u, 1] * TauCeti.diagGL ![x₀, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [z_u, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hmem, hcover, hinj⟩ := locMaxCompact_tame_coset_reps w_q₀ (New.v_uniformizer w_q₀)
  have hlev := isLocalLevelAt_of_isMaximalCompactAt hK_max
  rw [hmap_diag, quatHeckeT, ← quatLocEmb_diagGL (New.uniformizer w_q₀) 1, quatHeckeOp_eq_sum_of_local_reps hlev hmem hcover hinj hf]
  refine (quatHeckeOp_eq_sum_of_local_reps hlev (fun o ↦ ?_) (fun k hk ↦ ?_) hinj hf).symm
  · obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := hmem o; exact ⟨k₁ * TauCeti.diagGL ![z_u, 1], mul_mem hk₁ hz_mem, k₂, hk₂, by rw [heq, hdiag_eq]; group⟩
  · obtain ⟨o, ho⟩ := hcover (k * (TauCeti.diagGL ![z_u, 1])⁻¹) (mul_mem hk (inv_mem hz_mem)); exact ⟨o, by rwa [mul_assoc _ (TauCeti.diagGL ![z_u, 1])⁻¹, hdiag_eq, inv_mul_cancel_left] at ho⟩

lemma compositeOpAux_split_T_list_expansion (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p) (S : TwistedTraceSetup Q p σ w_v hw_v x) (w_pick : New.FinPlace F → New.FinPlace L)
    (e' : New.FinPlace F → ℕ) : ∀ (l : List (New.FinPlace F)), l.Nodup →
      (∀ u ∈ l, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
        ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∃ (m : ℕ) (c : Fin m → ℂ) (g_T : Fin m → ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)),
        (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : Q.D.QuatAdelic → V}, (∀ u ∈ S.K'_F, ∀ g, f (g * u) = f g) →
          (l.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e' u).prod f =
            ∑ j : Fin m, c j • (l.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (g_T j u)) S.K'_F).prod f) ∧
        (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : (baseChangeQuat Q.D L).QuatAdelic → V}, (∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) →
          (l.map fun u ↦ quatHeckeT (baseChangeQuat Q.D L) (w_pick u)
              (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F))) S.K_L ^ e' u).prod f =
            ∑ j : Fin m, c j • (l.map fun u ↦ quatHeckeOp (quatLocEmb (baseChangeQuat Q.D L) (w_pick u)
                (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F)))
                (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T j ((w_pick u).below F)))) S.K_L).prod f)
  | [], _, _ => ⟨1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ by simp, fun _ ↦ by simp⟩
  | u :: l', hnodup, hl => by
    classical
    obtain ⟨hu_not, hl'_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hu_S, hwu, hu_SL, hsplit⟩ := hl u List.mem_cons_self
    obtain ⟨m', c', g_T', hF', hL'⟩ := compositeOpAux_split_T_list_expansion hp hdeg hσ_ord S w_pick e' l' hl'_nodup (fun w hw ↦ hl w (List.mem_cons_of_mem u hw))
    have hu_ram : u ∉ S.Ram_aux := fun hram ↦ by
      obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsplit; have hq := (S.Ram_aux_props u hram).2.2.2.2.2.1; exact hne ((hq w₁ hw₁).trans (hq w₂ hw₂).symm)
    have hK_F := S.maxCompact_F_off u hu_S fun w hw ↦ ((S.unram_off_SL u hu_S hu_ram).2.1 w hw).1
    have hhelper : ∀ (u' : New.FinPlace F) (w' : New.FinPlace L) (hw' : w'.below F = u'), IsMaximalCompactAt Q.D S.K'_F u' (Q.φ u') →
        IsMaximalCompactAt (baseChangeQuat Q.D L) S.K_L w' (baseChangeFinSplit Q.D rfl (Q.φ (w'.below F))) →
        Function.Bijective (New.locMap (algebraMap F L) hw') →
        ∃ (mu : ℕ) (cu : Fin mu → ℂ) (gu : Fin mu → GL (Fin 2) (New.LocField u')),
          (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : Q.D.QuatAdelic → V}, (∀ k ∈ S.K'_F, ∀ g, f (g * k) = f g) →
            (quatHeckeT Q.D u' (Q.φ u') S.K'_F ^ e' u') f = ∑ i : Fin mu, cu i • quatHeckeOp (quatLocEmb Q.D u' (Q.φ u') (gu i)) S.K'_F f) ∧
          (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : (baseChangeQuat Q.D L).QuatAdelic → V}, (∀ k ∈ S.K_L, ∀ g, f (g * k) = f g) →
            (quatHeckeT (baseChangeQuat Q.D L) w' (baseChangeFinSplit Q.D rfl (Q.φ (w'.below F))) S.K_L ^ e' u') f =
              ∑ i : Fin mu, cu i • quatHeckeOp (quatLocEmb (baseChangeQuat Q.D L) w' (baseChangeFinSplit Q.D rfl (Q.φ (w'.below F)))
                (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
                  (cast (congrArg (fun p ↦ GL (Fin 2) (New.LocField p)) hw'.symm) (gu i)))) S.K_L f) := by
      rintro _ w' rfl hKF hKL hbij; exact quatHeckeT_pow_split_expansion rfl hbij (Q.φ (w'.below F)) hKF hKL (e' (w'.below F))
    obtain ⟨mu, cu, gu, huF, huL⟩ := hhelper u (w_pick u) hwu hK_F (S.maxCompact_off_SL (w_pick u) hu_SL)
      ((split_place_structure S hp hdeg hσ_ord hsplit hwu).2.2.2.1 (w_pick u) hwu)
    let eqv := finProdFinEquiv (m := m') (n := mu)
    refine ⟨m' * mu, fun k ↦ c' (eqv.symm k).1 * cu (eqv.symm k).2,
      fun k y ↦ if hy : y = u then cast (congrArg (fun p ↦ GL (Fin 2) (New.LocField p)) hy.symm) (gu (eqv.symm k).2) else g_T' (eqv.symm k).1 y, ?_, ?_⟩
    · intro V _ _ f hf
      let hpF := fun y g₀ (g : Q.D.QuatAdelic → V) hg ↦ compositeOpAux_quatHeckeOp_rightInv ((mem_K'_F_iff_and_isLocalLevelAt S).2 y)
        ((isOpen_isCompact_K_loc S).1 y).1 ((isOpen_isCompact_K_loc S).1 y).2 g₀ g hg
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [hF' hf, map_sum]
      simp_rw [map_smul, huF (compositeOpAux_list_prod_rightInv S.K'_F _ (fun y g hg ↦ hpF y _ g hg) l' hf), Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type', ← eqv.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [↓reduceDIte, cast_eq]; congr 2
      exact compositeOpAux_list_prod_eq_of_rightInv S.K'_F _ _ (fun y g hg ↦ hpF y _ g hg) l' (fun y hy g _ ↦ by simp [show y ≠ u from fun h ↦ hu_not (h ▸ hy)]) hf
    · intro V _ _ f hf
      let hpL := fun y g₀ (g : (baseChangeQuat Q.D L).QuatAdelic → V) hg ↦ compositeOpAux_quatHeckeOp_rightInv
        ((mem_K_L_iff_and_isLocalLevelAt S).2 (w_pick y)) ((isOpen_isCompact_K_loc S).2 (w_pick y)).1 ((isOpen_isCompact_K_loc S).2 (w_pick y)).2 g₀ g hg
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [hL' hf, map_sum]
      simp_rw [map_smul, huL (compositeOpAux_list_prod_rightInv S.K_L _ (fun y g hg ↦ hpL y _ g hg) l' hf), Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type', ← eqv.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [hwu, ↓reduceDIte]; congr 2
      exact compositeOpAux_list_prod_eq_of_rightInv S.K_L _ _ (fun y g hg ↦ hpL y _ g hg) l' (fun y hy g _ ↦ by
        have hyu : (w_pick y).below F ≠ u := by rw [(hl y (List.mem_cons_of_mem u hy)).2.1]; exact fun h ↦ hu_not (h ▸ hy)
        simp [hyu]) hf

end CompositeOpAux
end Lib.HilbertGalois.BaseChange
