"""Run 1224, one check: the liquid net again with a wider packet (6) on a larger net, heavy body 16 away."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224')
src = open('sims/run1224/run.py').read().split('print("lattice")')[0]; exec(src)
fall('liquid, wider', Net(*liquid(60), 0.48), 1.5, 16.0, 6.0, 1.0, 100, 20)
