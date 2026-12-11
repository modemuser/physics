import json, os, sys
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
_src = open("<local-path>").read().split("# ---------- item 3")[0]
exec(_src)
OUT = {}
HERE = "<local-path>"
