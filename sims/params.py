"""Read a setting by name from the register of variables (registry/variables.json).

    from sims.params import var, variables_used      # or load this file by path
    day = var('DAY')                                   # 24; fractions come back as fractions.Fraction
    json.dump({..., 'variables_used': variables_used()}, open('results.json', 'w'))

A run that reads its settings here names them; variables_used() lists what it asked for, with the values it got,
for its results.json. Set THE_ONE_VARIABLES to the path of a copy of the register to run with tweaked values
(scripts/variables.py --file COPY set NAME VALUE)."""
import json, os, re
from fractions import Fraction

_FILE = os.environ.get('THE_ONE_VARIABLES') or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'registry', 'variables.json')
_cache = None
_used = {}

def _parse(x):
    if isinstance(x, bool) or x == 'free': return x
    if isinstance(x, list): return [_parse(y) for y in x]
    if isinstance(x, str) and re.fullmatch(r'-?\d+/\d+', x.replace(' ', '')): return Fraction(x.replace(' ', ''))
    return x

def var(name):
    """The value of a registered variable; records that this run used it."""
    global _cache
    if _cache is None:
        _cache = {v['name']: v for v in json.load(open(_FILE))['variables']}
    if name not in _cache:
        raise KeyError(f'{name} is not in {_FILE}; register it first (registry/README.md, section Variables)')
    v = _cache[name]
    if v['value'] == 'free':
        raise ValueError(f'{name} is free (a parameter for each body or cell); the run must choose and state its own value')
    _used[name] = v['value']
    return _parse(v['value'])

def variables_used():
    """The names this run asked for, with their stored values (JSON-ready), and which register file was read."""
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    f = os.path.abspath(_FILE)
    return dict(_used, _file=os.path.relpath(f, repo) if f.startswith(repo + os.sep) else f)
