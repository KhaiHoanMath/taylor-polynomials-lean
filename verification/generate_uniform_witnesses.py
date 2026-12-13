#!/usr/bin/env python3
"""Reproduce integer Fourier witnesses; Lean independently proves every bound."""

from pathlib import Path
import math
import re

root = Path(__file__).resolve().parents[1]
source = (root/'TaylorGalois/FourierData.lean').read_text()
qtext = source.split('private def quarter : Nat := pack 1099511627776',1)[1].split(']',1)[0].split('[',1)[1]
quarter = [int(x) for x in re.findall(r'\d+',qtext)]
scale = 10**12
precision = 100000
base = 2**23
def index(t):
    r=t%420
    return min(r,420-r)
def digit(t):
    r=min(t,420-t)
    a=quarter[min(r,210-r)]
    return scale+a if r<=105 else scale-a
def error(t): return 60*index(t)**2
def denom(t): return 2*scale-digit(index(2*t))-error(2*t)
def numer(m,t): return 2*scale-digit(index(2*m*t))+error(2*m*t)
rows=[]
for m in range(210):
    values=[0]+[math.isqrt(precision**2*numer(m,t)//denom(t))+1 for t in range(1,210)]
    assert max(values)<base
    assert all(precision**2*numer(m,t)<=values[t]**2*denom(t) for t in range(1,210))
    rows.append(sum(v<<(23*t) for t,v in enumerate(values)))
data=['import TaylorGalois.FourierData','','/-! # Integer witnesses for the uniform four-prime Fourier test',
      '', 'The packed radii are candidate upper bounds. Their squared inequalities and',
      'the final Fourier sums are independently checked by kernel reduction in',
      '`FourierUniformCertificate`. No square-root computation is trusted.', '-/',
      '', 'namespace TaylorGalois.Fourier26.Uniform','',
      'def index (t : ℕ) : ℕ := min (t % 420) (420 - t % 420)',
      'def error (t : ℕ) : ℕ := 60 * index t * index t',
      'def denominator (t : ℕ) : ℕ := 2 * scale - digit (index (2*t)) - error (2*t)',
      'def numerator (m t : ℕ) : ℕ := 2 * scale - digit (index (2*m*t)) + error (2*m*t)',
      'def precision : ℕ := 100000', '',
      '/-- One packed row for each interval length modulo 210. -/',
      'private def packed : ℕ → ℕ']
data += [f'  | {m} => {row}' for m,row in enumerate(rows)]
data += ['  | _ => 0','','def radius (m t : ℕ) : ℕ :=',
         '  if t % 210 = 0 then precision*m else',
         '    (packed (m%210) >>> (23*(t%210))) % 8388608','',
         'def checkRadii (m : ℕ) : Bool :=',
         '  every (fun t => decide (precision^2*numerator m (t+1) ≤',
         '    (radius m (t+1))^2*denominator (t+1))) 209','',
         'def majorant (m q l : ℕ) : ℕ :=',
         '  total (fun k => radius m ((210/q)*k+q*l)) q','',
         'def checkBlock (m q l : ℕ) : Bool :=',
         '  decide ((200*majorant m q l)^2 < 199^2*q*(precision*m)^2)','',
         'def checkDivisor (m q : ℕ) : Bool :=',
         '  if 1 < q ∧ 210%q = 0 then every (checkBlock m q) (210/q) else true','',
         'def checkLength (m : ℕ) : Bool := every (checkDivisor m) 211','',
         'set_option maxRecDepth 10000','set_option maxHeartbeats 50000000','',
         'theorem denominator_pos_cert :',
         '    every (fun t => decide (0 < denominator (t+1))) 209 = true := by decide +kernel','',
         'end TaylorGalois.Fourier26.Uniform','']
(root/'TaylorGalois/FourierUniformData.lean').write_text('\n'.join(data).replace('ℕ','Nat'))
cert=['import TaylorGalois.FourierUniformData','',
      '/-! # Kernel verification of the uniform Fourier witnesses', '',
      'Squared-radius and final-sum inequalities are checked separately for',
      'each length to keep kernel normalization memory bounded.', '-/','',
      'namespace TaylorGalois.Fourier26.Uniform','',
      'set_option maxRecDepth 10000','set_option maxHeartbeats 10000000',
      'set_option Elab.async false','']
for m in range(210):
    cert += [f'private theorem radii{m} : checkRadii {m} = true := by decide +kernel']
cert += ['', 'private theorem all_radii : every checkRadii 210 = true := by',
         '  simp only [every, Bool.and_self, ' + ', '.join(f'radii{m}' for m in range(210)) + ']']
cert += ['', 'theorem radius_cert {m : ℕ} (hm : m < 210) : checkRadii m = true :=',
         '  each all_radii hm','']
for m in range(35,245):
    cert += [f'private theorem length{m} : checkLength {m} = true := by decide +kernel']
cert += ['', 'private theorem all_lengths : every (fun j => checkLength (j+35)) 210 = true := by',
         '  simp only [every, Nat.reduceAdd, Bool.and_self, ' + ', '.join(f'length{m}' for m in range(35,245)) + ']']
cert += ['', 'theorem uniform_cert {m : ℕ} (hm : 35 ≤ m) (hu : m < 245) :',
         '    checkLength m = true := by', '  have hi : m-35 < 210 := by omega',
         '  have h := each all_lengths hi',
         '  simpa only [show m-35+35=m by omega] using h','',
         'end TaylorGalois.Fourier26.Uniform','']
(root/'TaylorGalois/FourierUniformCertificate.lean').write_text('\n'.join(cert).replace('ℕ','Nat'))
print(f'Wrote {len(rows)} packed radius rows; the generated bounds are independently certified by Lean.')
