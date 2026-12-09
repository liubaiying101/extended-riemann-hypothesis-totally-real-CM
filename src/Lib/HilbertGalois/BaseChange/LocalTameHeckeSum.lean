module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.Adelic.Hecke.ClassSums

/-!
# Local embedding at a split place and Hecke operators as finite coset sums

* `quatLocEmb`: the embedding `GL₂(F_u) →* Dˣ(𝔸_F^f)` through `φ_u⁻¹` at `u`
  (`quatLocEmb_diagGL`, `evalAt_quatLocEmb`, `quatLocEmb_scalar`);
* `isLocalLevelAt_of_isMaximalCompactAt`, `quatLocEmb_mem_of_isMaximalCompactAt`;
* `quatLocEmb_conj_mem`: conjugating `k ∈ K` by `quatLocEmb h` only changes its `u`-component;
* `quatHeckeOp_eq_sum_of_local_reps`: for a level `K` with exact `u`-component `L_u`, the Hecke
  operator of `quatLocEmb g₀` on right-`K`-invariant functions is the finite sum of right
  translations by any system of left coset representatives of `L_u` in `L_u g₀ L_u`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameHeckeSum

variable {F : Type} [Field F] [NumberField F]

private def locEmb (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    GL (Fin 2) (New.LocField v) →* D.QuatAdelic := (D.singleQuatUnit v).comp (Units.map φ_v.symm.toMonoidHom)
private def locProj (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    D.QuatAdelic →* GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom).comp (D.evalAt v)
private lemma evalAt_singleQuatUnit_self (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)
private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])
private lemma locProj_locEmb (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (g : GL (Fin 2) (New.LocField v)) :
    locProj D v φ_v (locEmb D v φ_v g) = g := by ext i j; simp [locProj, locEmb, evalAt_singleQuatUnit_self]
private lemma eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic} (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y := Units.ext (QuaternionAlgebra.ext
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w)))
private lemma commute_locEmb_of_evalAt_eq_one (D : QuatAlg F) {v : New.FinPlace F} (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {k : D.QuatAdelic} (hk : D.evalAt v k = 1) (g : GL (Fin 2) (New.LocField v)) : Commute k (locEmb D v φ_v g) :=
  eq_of_forall_evalAt D fun w ↦ by by_cases hw : w = v <;> [(subst hw; simp [hk]); simp [locEmb, evalAt_singleQuatUnit_ne D hw]]
private lemma split_of_isLocalLevelAt (D : QuatAlg F) {K : Subgroup D.QuatAdelic} {v : New.FinPlace F} {φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {L : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L) {k : D.QuatAdelic} (hk : k ∈ K) :
    ∃ k_off ∈ K, D.evalAt v k_off = 1 ∧ k = k_off * locEmb D v φ_v (locProj D v φ_v k) :=
  ⟨k * (locEmb D v φ_v (locProj D v φ_v k))⁻¹, mul_mem hk (inv_mem (hlev.1 _ (hlev.2 k hk))), by simp [locEmb, locProj, evalAt_singleQuatUnit_self]; ext1; simp, by group⟩
private lemma quatHeckeOp_local_eq_sum {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F} {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u) {g_loc : GL (Fin 2) (New.LocField u)} {ι : Type*} [Fintype ι] {a_loc : ι → GL (Fin 2) (New.LocField u)}
    (hmem : ∀ i, a_loc i ∈ doubleCoset g_loc (L_u : Set (GL (Fin 2) (New.LocField u))) L_u) (hcover : ∀ x ∈ doubleCoset g_loc (L_u : Set (GL (Fin 2) (New.LocField u))) L_u, ∃ i, (a_loc i : GL (Fin 2) (New.LocField u) ⧸ L_u) = x)
    (hinj : Function.Injective fun i ↦ (a_loc i : GL (Fin 2) (New.LocField u) ⧸ L_u)) {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V} (hf : ∀ w ∈ K, ∀ x : D.QuatAdelic, f (x * w) = f x) :
    quatHeckeOp (locEmb D u φ_u g_loc) K f = ∑ i : ι, quatRightTranslate (locEmb D u φ_u (a_loc i)) f := by
  classical
  let g := locEmb D u φ_u g_loc; let a : ι → D.QuatAdelic := fun i ↦ locEmb D u φ_u (a_loc i)
  have hmem_gl : ∀ i, a i ∈ doubleCoset g (K : Set D.QuatAdelic) K := fun i ↦ by obtain ⟨l₁, hl₁, l₂, hl₂, heq⟩ := mem_doubleCoset.mp (hmem i); exact mem_doubleCoset.mpr ⟨locEmb D u φ_u l₁, hlev.1 _ hl₁, locEmb D u φ_u l₂, hlev.1 _ hl₂, by simp [a, g, ← map_mul, heq]⟩
  have hcover_gl : ∀ x ∈ doubleCoset g (K : Set D.QuatAdelic) K, ∃ i, (a i : D.QuatAdelic ⧸ K) = x := by
    rintro x hx; obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx; obtain ⟨k_off, hk_off, hev_off, hk₁_eq⟩ := split_of_isLocalLevelAt D hlev hk₁
    obtain ⟨i, hi⟩ := hcover _ (mem_doubleCoset.mpr ⟨locProj D u φ_u k₁, hlev.2 k₁ hk₁, 1, one_mem _, (mul_one _).symm⟩); refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    have hk_eq' : k₁ * g * k₂ = locEmb D u φ_u (locProj D u φ_u k₁ * g_loc) * (k_off * k₂) := by conv_lhs => rw [hk₁_eq]; change k_off * locEmb D u φ_u (locProj D u φ_u k₁) * locEmb D u φ_u g_loc * k₂; rw [mul_assoc k_off, ← map_mul, (commute_locEmb_of_evalAt_eq_one D φ_u hev_off _).eq, mul_assoc]
    rw [hk_eq', show (a i)⁻¹ * (locEmb D u φ_u (locProj D u φ_u k₁ * g_loc) * (k_off * k₂)) = locEmb D u φ_u ((a_loc i)⁻¹ * (locProj D u φ_u k₁ * g_loc)) * (k_off * k₂) by simp [a, map_mul, map_inv, mul_assoc]]
    exact mul_mem (hlev.1 _ (QuotientGroup.eq.mp hi)) (mul_mem hk_off hk₂)
  have hinj_gl : Function.Injective fun i ↦ (a i : D.QuatAdelic ⧸ K) := fun i₁ i₂ h ↦ by have hloc := hlev.2 _ (QuotientGroup.eq.mp h); change locProj D u φ_u ((locEmb D u φ_u (a_loc i₁))⁻¹ * locEmb D u φ_u (a_loc i₂)) ∈ L_u at hloc; rw [map_mul, map_inv, locProj_locEmb, locProj_locEmb] at hloc; exact hinj (QuotientGroup.eq.mpr hloc)
  let img := Set.range fun i : ι ↦ (a i : D.QuatAdelic ⧸ K); have : Finite img := (Set.finite_range _).to_subtype
  have hfin : Finite (DecompQuotient K K g) := Finite.of_injective (fun v : DecompQuotient K K g ↦ (⟨((v.out : D.QuatAdelic) * g : D.QuatAdelic ⧸ K), hcover_gl _ (mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, (mul_one _).symm⟩)⟩ : img)) fun v₁ v₂ h ↦ mk_out_mul_injective K K g (congrArg Subtype.val h)
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hmatch : ∀ v : DecompQuotient K K g, ∃ i : ι, (a i : D.QuatAdelic ⧸ K) = ((v.out : D.QuatAdelic) * g) := fun v ↦ hcover_gl _ (mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, (mul_one _).symm⟩)
  choose φ hφ using hmatch; have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ mk_out_mul_injective K K g ((hφ v₁).symm.trans ((congrArg (fun i ↦ (a i : _ ⧸ K)) h).trans (hφ v₂)))
  have hφ_surj : Function.Surjective φ := fun i ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := mem_doubleCoset.mp (hmem_gl i); let v : DecompQuotient K K g := QuotientGroup.mk ⟨k₁, hk₁⟩; obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁, hk₁⟩
    have hout : (v.out : D.QuatAdelic) = k₁ * n := by simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq : ((v.out : D.QuatAdelic) * g : D.QuatAdelic ⧸ K) = a i := by rw [QuotientGroup.eq, heq, hout, show (k₁ * (n : D.QuatAdelic) * g)⁻¹ * (k₁ * g * k₂) = (g⁻¹ * (n : D.QuatAdelic) * g)⁻¹ * k₂ by group]; exact K.mul_mem (K.inv_mem (conj_mem_of_stabilizer g n)) hk₂
    exact ⟨v, hinj_gl ((hφ v).trans hq)⟩
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply]; refine Fintype.sum_bijective φ ⟨hφ_inj, hφ_surj⟩ _ _ fun v ↦ ?_
  have hu : ((a (φ v))⁻¹ * ((v.out : D.QuatAdelic) * g)) ∈ K := QuotientGroup.eq.mp (hφ v); ext1 x; change f (x * (v.out * g)) = f (x * a (φ v))
  rw [show x * ((v.out : D.QuatAdelic) * g) = (x * a (φ v)) * ((a (φ v))⁻¹ * ((v.out : D.QuatAdelic) * g)) by group, hf _ hu]
private lemma singleQuatUnit_scalar_eq_scalarAdelic (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (u : (New.LocField v)ˣ) :
    D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = D.scalarAdelic (New.locIdele v u) := by
  have hφ : ((Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.scalar (Fin 2) u) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
      algebraMap (New.LocField v) (D.atFinPlace v) u.val := by
    change φ_v.symm (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) (New.LocField v)) = _
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) (New.LocField v)) = algebraMap _ _ u.val by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal], φ_v.symm.commutes]
  apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · ext1 w; change (1 + New.singleAdele v ((_ : D.atFinPlace v).re - 1) : New.𝔸f F) w = (New.locIdele v u : New.𝔸f F) w
    rw [hφ]; by_cases hw : w = v <;> [(subst hw; simp [New.singleAdele, New.locIdele]); simp [hw]]
  all_goals ext1 w; change (New.singleAdele v _ : New.𝔸f F) w = 0; rw [hφ]; simp [New.singleAdele]

/-- Local embedding `GL₂(F_u) →* Dˣ(𝔸_F^f)` at the place `u` through the splitting `φ_u`. -/
def quatLocEmb (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) :
    GL (Fin 2) (New.LocField u) →* D.QuatAdelic :=
  (D.singleQuatUnit u).comp (Units.map φ_u.symm.toMonoidHom)

variable {D : QuatAlg F} {u : New.FinPlace F}
  {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}

/-- `quatLocEmb` of a diagonal matrix is `D.diagAtPlace`. -/
theorem quatLocEmb_diagGL (a b : (New.LocField u)ˣ) :
    quatLocEmb D u φ_u (TauCeti.diagGL ![a, b]) = D.diagAtPlace u φ_u a b :=
  rfl

/-- The `u`-component of `quatLocEmb g`, read through `φ_u`, is `g`. -/
theorem evalAt_quatLocEmb (g : GL (Fin 2) (New.LocField u)) :
    Units.map φ_u.toMonoidHom (D.evalAt u (quatLocEmb D u φ_u g)) = g := by
  exact locProj_locEmb D u φ_u g

/-- `quatLocEmb` of the scalar matrix `y` is the central idele `y` at `u`. -/
theorem quatLocEmb_scalar (y : (New.LocField u)ˣ) :
    quatLocEmb D u φ_u (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
      D.scalarAdelic (New.locIdele u y) := by
  exact singleQuatUnit_scalar_eq_scalarAdelic D u φ_u y

/-- A level maximal compact at `u` has exact `u`-component `GL₂(𝓞_u)`. -/
theorem isLocalLevelAt_of_isMaximalCompactAt {K : Subgroup D.QuatAdelic}
    (hK_max : IsMaximalCompactAt D K u φ_u) : IsLocalLevelAt D K u φ_u (locMaxCompact u) := by
  refine ⟨fun g hg ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨M, rfl⟩ := hg
    exact hK_max.1 M
  · obtain ⟨M, hM⟩ := hK_max.2 k hk
    exact ⟨M, hM⟩

/-- A level maximal compact at `u` contains `quatLocEmb (GL₂(𝓞_u))`. -/
theorem quatLocEmb_mem_of_isMaximalCompactAt {K : Subgroup D.QuatAdelic}
    (hK_max : IsMaximalCompactAt D K u φ_u) {g : GL (Fin 2) (New.LocField u)}
    (hg : g ∈ locMaxCompact u) : quatLocEmb D u φ_u g ∈ K := by
  obtain ⟨M, rfl⟩ := hg
  exact hK_max.1 M

/-- **Conjugation at one place**: if `k ∈ K` has `u`-component `κ` with `quatLocEmb κ ∈ K` and
`quatLocEmb (h⁻¹ κ h) ∈ K`, then `(quatLocEmb h)⁻¹ * k * quatLocEmb h ∈ K`. -/
theorem quatLocEmb_conj_mem {K : Subgroup D.QuatAdelic} {k : D.QuatAdelic} (hk : k ∈ K)
    (h : GL (Fin 2) (New.LocField u))
    (hκ : quatLocEmb D u φ_u (Units.map φ_u.toMonoidHom (D.evalAt u k)) ∈ K)
    (hconj : quatLocEmb D u φ_u
      (h⁻¹ * Units.map φ_u.toMonoidHom (D.evalAt u k) * h) ∈ K) :
    (quatLocEmb D u φ_u h)⁻¹ * k * quatLocEmb D u φ_u h ∈ K := by
  have hoff : D.evalAt u (k * (locEmb D u φ_u (locProj D u φ_u k))⁻¹) = 1 := by
    simp [locEmb, locProj, evalAt_singleQuatUnit_self]; ext1; simp
  change locEmb D u φ_u (locProj D u φ_u k) ∈ K at hκ
  change locEmb D u φ_u (h⁻¹ * locProj D u φ_u k * h) ∈ K at hconj
  change (locEmb D u φ_u h)⁻¹ * k * locEmb D u φ_u h ∈ K
  generalize locProj D u φ_u k = κ at hoff hκ hconj
  have hcomm := commute_locEmb_of_evalAt_eq_one D φ_u hoff h⁻¹
  have key : (locEmb D u φ_u h)⁻¹ * k * locEmb D u φ_u h =
      (k * (locEmb D u φ_u κ)⁻¹) * locEmb D u φ_u (h⁻¹ * κ * h) := by
    calc (locEmb D u φ_u h)⁻¹ * k * locEmb D u φ_u h
        = locEmb D u φ_u h⁻¹ * (k * (locEmb D u φ_u κ)⁻¹) * locEmb D u φ_u κ *
            locEmb D u φ_u h := by rw [map_inv]; group
      _ = (k * (locEmb D u φ_u κ)⁻¹) * locEmb D u φ_u h⁻¹ * locEmb D u φ_u κ *
            locEmb D u φ_u h := by rw [hcomm.eq]
      _ = (k * (locEmb D u φ_u κ)⁻¹) * locEmb D u φ_u (h⁻¹ * κ * h) := by
          rw [map_mul, map_mul]; group
  rw [key]
  exact mul_mem (mul_mem hk (inv_mem hκ)) hconj

/-- **Hecke operator as a finite sum over local coset representatives**: if `K` has exact
`u`-component `L_u` and `a : ι → GL₂(F_u)` is a finite system of representatives of the left
cosets of `L_u` in `L_u g₀ L_u`, then on right-`K`-invariant functions
`quatHeckeOp (quatLocEmb g₀) K = ∑ i, R(quatLocEmb (a i))`. -/
theorem quatHeckeOp_eq_sum_of_local_reps {K : Subgroup D.QuatAdelic}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u)
    {g₀ : GL (Fin 2) (New.LocField u)} {ι : Type*} [Fintype ι]
    {a : ι → GL (Fin 2) (New.LocField u)}
    (hmem : ∀ i, ∃ k₁ ∈ L_u, ∃ k₂ ∈ L_u, a i = k₁ * g₀ * k₂)
    (hcover : ∀ k ∈ L_u, ∃ i, (a i)⁻¹ * (k * g₀) ∈ L_u)
    (hinj : ∀ i j, (a i)⁻¹ * a j ∈ L_u → i = j)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ w ∈ K, ∀ g : D.QuatAdelic, f (g * w) = f g) :
    quatHeckeOp (quatLocEmb D u φ_u g₀) K f =
      ∑ i, quatRightTranslate (quatLocEmb D u φ_u (a i)) f := by
  refine quatHeckeOp_local_eq_sum hlev (g_loc := g₀) (a_loc := a) (fun i ↦ ?_) (fun y hy ↦ ?_)
    (fun i j h ↦ hinj i j (QuotientGroup.eq.mp h)) hf
  · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := hmem i
    exact mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, h⟩
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨i, hi⟩ := hcover k₁ hk₁
    refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    have : (a i)⁻¹ * (k₁ * g₀ * k₂) = (a i)⁻¹ * (k₁ * g₀) * k₂ := by group
    rw [this]
    exact mul_mem hi hk₂

end TameHeckeSum

end Lib.HilbertGalois.BaseChange
